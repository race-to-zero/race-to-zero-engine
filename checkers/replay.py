#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Standalone reproducible Lean 4 replay verifier for Race to Zero plans.

Security properties:
- Enforces strict bounded JSON parsing (byte cap, pre-parse nesting depth limit,
  duplicate-key rejection, rejection of NaN/Infinity, floats, and bools-as-ints).
- Resolves frozen task specifications strictly inside this trusted verifier;
  participants cannot override specs, tolerances, budgets, or checkers.
- Generates a strictly data-only Lean 4 snippet containing only validated
  integers and fixed enum constructors mapped from whitelisted tokens. Never
  interpolates participant strings, filenames, imports, tactics, or code.
- Runs `lake env lean` in an isolated temporary directory with a hard timeout
  and verifies `#print axioms` allows only `{propext, Classical.choice, Quot.sound}`.
- Fails closed on timeout, missing Lean tooling, non-zero exit, or disallowed axiom.

Note on signing:
- This local verifier emits `receipt_sha256` over the canonical receipt JSON.
  Production cryptographic signing uses an external operator key held outside
  the repository and workers (no key material is embedded or accepted here).
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

RECEIPT_VERSION = "rtz-receipt-v1"
EXPECTED_LEAN_VERSION = "4.14.0"
MAX_PAYLOAD_BYTES = 65536
MAX_JSON_DEPTH = 8
LEAN_TIMEOUT_SECONDS = 120

SUPPORTED_RACES: frozenset[str] = frozenset({
    "demo-spmv",
    "demo-causal",
    "demo-ternary",
    "a01-training-tile",
    "n03-competitive-v2",
    "o02-topk-v1",
})

_PARENT_ID_RE = re.compile(r"^[A-Za-z0-9._:-]{1,64}$")

_OP_KIND_LEAN = {"add": ".add", "sub": ".sub"}
_BWD_ORDER_LEAN = {"k_major": ".kMajor", "q_major": ".qMajor"}

_LEAN_DIR = pathlib.Path(__file__).resolve().parent / "lean"
_CHECK_AXIOMS_PATH = _LEAN_DIR / "check_axioms.py"

# Trusted frozen tutorial / pilot constants (must match the Lean modules).
_N03_ROWS: tuple[tuple[int, ...], ...] = (
    (0, 3, 5),
    (1, 2, 7),
    (0, 2, 5),
    (3, 4, 6),
    (1, 3, 6),
    (2, 4, 7),
    (0, 4, 5),
    (1, 6, 7),
)
_N03_CACHE_CAPACITY = 3

_A01_TUTORIAL_SEQ_LEN = 512
_A01_TUTORIAL_MAX_BANDS = 12
_A01_TUTORIAL_ALLOWED_HEIGHTS = frozenset({16, 32, 64})

_M03_NUM_INPUTS = 32
_M03_NUM_OUTPUTS = 16
_M03_MAX_OPS = 96
_M03_W: tuple[tuple[int, ...], ...] = (
    (1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1),
    (-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0),
    (0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1),
    (1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1),
)

# Frozen pilot A01-1 training specification (matches RaceToZero.A01Training.a01_1Spec).
_A01_TRAINING_SPEC = {
    "batch": 2,
    "heads": 8,
    "seqLen": 512,
    "headDim": 64,
    "memCapBytes": 65536,
    "maxLaunches": 128,
}
_A01_TRAINING_ALLOWED_DIMS = frozenset({16, 32, 64})

_N03_V2_SPECS: dict[str, dict[str, Any]] = {
    "N03-1": {
        "lean_spec": "RaceToZero.N03Competitive.case1Spec",
        "num_rows": 16,
        "cache_capacity": 5,
        "perm_table_blocks": 1,
        "restore_rows_per_block": 4,
        "rows": ((8, 12, 13, 14, 15), (0, 1, 2, 3, 13), (4, 5, 6, 7, 14), (8, 9, 10, 11, 12), (5, 12, 13, 14, 15), (0, 1, 2, 3, 6), (0, 4, 5, 6, 7), (6, 8, 9, 10, 11), (4, 12, 13, 14, 15), (0, 1, 2, 3, 5), (0, 4, 5, 6, 7), (8, 9, 10, 11, 12), (6, 12, 13, 14, 15), (0, 1, 2, 3, 8), (4, 5, 6, 7, 10), (8, 9, 10, 11, 12)),
    },
    "N03-2": {
        "lean_spec": "RaceToZero.N03Competitive.case2Spec",
        "num_rows": 32,
        "cache_capacity": 6,
        "perm_table_blocks": 2,
        "restore_rows_per_block": 4,
        "rows": ((12, 13, 14, 15, 18), (0, 1, 2, 3, 12), (20, 21, 22, 23, 24), (8, 9, 10, 11, 21), (9, 28, 29, 30, 31), (16, 17, 18, 19, 21), (4, 5, 6, 7, 18), (24, 25, 26, 27, 29), (12, 13, 14, 15, 16), (0, 1, 2, 3, 13), (20, 21, 22, 23, 28), (8, 9, 10, 11, 18), (10, 28, 29, 30, 31), (16, 17, 18, 19, 25), (4, 5, 6, 7, 10), (0, 24, 25, 26, 27), (12, 13, 14, 15, 18), (0, 1, 2, 3, 5), (20, 21, 22, 23, 29), (8, 9, 10, 11, 20), (8, 28, 29, 30, 31), (16, 17, 18, 19, 20), (4, 5, 6, 7, 18), (1, 24, 25, 26, 27), (12, 13, 14, 15, 21), (0, 1, 2, 3, 12), (20, 21, 22, 23, 26), (8, 9, 10, 11, 22), (2, 28, 29, 30, 31), (16, 17, 18, 19, 30), (4, 5, 6, 7, 10), (24, 25, 26, 27, 30)),
    },
    "N03-3": {
        "lean_spec": "RaceToZero.N03Competitive.case3Spec",
        "num_rows": 64,
        "cache_capacity": 7,
        "perm_table_blocks": 4,
        "restore_rows_per_block": 4,
        "rows": ((24, 25, 26, 28, 41), (0, 1, 2, 6, 8), (1, 40, 41, 42, 44), (16, 17, 18, 22, 42), (16, 56, 57, 58, 63), (32, 33, 34, 37, 41), (8, 9, 10, 11, 32), (0, 48, 49, 50, 54), (24, 25, 26, 31, 32), (0, 1, 2, 7, 24), (1, 40, 41, 42, 47), (16, 17, 18, 22, 34), (18, 56, 57, 58, 61), (32, 33, 34, 38, 49), (8, 9, 10, 14, 16), (9, 48, 49, 50, 55), (24, 25, 26, 28, 42), (0, 1, 2, 4, 24), (40, 41, 42, 47, 57), (16, 17, 18, 20, 25), (8, 56, 57, 58, 63), (32, 33, 34, 39, 58), (8, 9, 10, 12, 17), (8, 48, 49, 50, 53), (24, 25, 26, 27, 49), (0, 1, 2, 6, 10), (1, 40, 41, 42, 43), (16, 17, 18, 20, 34), (17, 56, 57, 58, 60), (32, 33, 34, 39, 58), (8, 9, 10, 15, 16), (48, 49, 50, 52, 58), (24, 25, 26, 31, 32), (0, 1, 2, 4, 17), (40, 41, 42, 47, 49), (16, 17, 18, 21, 24), (1, 56, 57, 58, 63), (32, 33, 34, 37, 56), (8, 9, 10, 14, 26), (2, 48, 49, 50, 53), (24, 25, 26, 27, 32), (0, 1, 2, 5, 10), (40, 41, 42, 43, 57), (16, 17, 18, 20, 32), (1, 56, 57, 58, 60), (32, 33, 34, 37, 56), (8, 9, 10, 13, 16), (9, 48, 49, 50, 51), (24, 25, 26, 28, 32), (0, 1, 2, 4, 26), (0, 40, 41, 42, 47), (16, 17, 18, 21, 33), (1, 56, 57, 58, 63), (32, 33, 34, 36, 42), (8, 9, 10, 13, 34), (48, 49, 50, 53, 56), (24, 25, 26, 29, 34), (0, 1, 2, 4, 8), (40, 41, 42, 44, 50), (16, 17, 18, 23, 41), (0, 56, 57, 58, 62), (32, 33, 34, 38, 49), (8, 9, 10, 14, 24), (9, 48, 49, 50, 55)),
    },
}

_O02_V1_SPECS: dict[str, dict[str, Any]] = {
    "O02-1": {"lean_spec": "RaceToZero.O02TopK.case1Spec", "width": 16, "top_k": 3, "max_comparators": 256},
    "O02-2": {"lean_spec": "RaceToZero.O02TopK.case2Spec", "width": 32, "top_k": 5, "max_comparators": 1024},
    "O02-3": {"lean_spec": "RaceToZero.O02TopK.case3Spec", "width": 64, "top_k": 8, "max_comparators": 4096},
}

_ASSUMPTIONS_BY_RACE: dict[str, list[str]] = {
    "demo-spmv": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (upstream Bean uses v4.36.0).",
        "Unranked tutorial: counts x-block LRU misses only; W is static and outputs write to original indices.",
        "Optimality (12 misses, 17 tied orders of 40,320) is established externally, not in this receipt.",
        "No GPU latency or general SpMV performance claim.",
    ],
    "demo-causal": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (upstream Bean uses v4.36.0).",
        "Unranked tutorial: forward score slots for one head only.",
        "Does not cover backward (dQ, dK, dV), softmax, BF16 rounding, memory traffic, or GPU latency.",
    ],
    "demo-ternary": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (upstream Bean uses v4.36.0).",
        "Unranked tutorial: exact arbitrary-precision integer (Int) semantics only.",
        "No finite-width overflow, floating-point, optimality, or GPU latency claim.",
    ],
    "a01-training-tile": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (upstream Bean uses v4.36.0).",
        "Discrete tile-plan contraction MAC model only (forward O plus backward dQ, dK, dV with explicit recomputation flag and order).",
        "Floating-point rounding, BF16/FP32 error bounds, softmax/exp/max/sum, 1/sqrt(D) scaling, dS elementwise ops, HBM traffic, and vendor CUDA/PTX lowering remain outside the proof.",
        "No GPU timing or performance claim follows from a proof receipt.",
    ],
    "n03-competitive-v2": [
        "Lean 4.14.0 kernel and Lake toolchain trusted.",
        "Clean-room Apache-2.0 competitive N03 v2 contract covering frozen cases N03-1 (64x64), N03-2 (256x256), and N03-3 (1024x1024).",
        "Charges exact fully-associative LRU cache misses plus permutation-table transfer and output-row restoration writes; proves bijection and exact output restoration.",
        "Floating-point SpMV arithmetic and wall-clock GPU timing remain separate from modeled block transfers.",
    ],
    "o02-topk-v1": [
        "Lean 4.14.0 kernel and Lake toolchain trusted.",
        "Clean-room Apache-2.0 competitive O02 v1 contract covering frozen cases O02-1 (N=16,k=3), O02-2 (N=32,k=5), and O02-3 (N=64,k=8).",
        "Universal stable top-k correctness with duplicate-key original-index tie-breaking proved via Knuth 0-1 Principle and compositional TopKCert soundness.",
        "Hardware depth and wall-clock latency remain separate from compare-exchange work counts.",
    ],
}

_THEOREM_BY_RACE: dict[str, str] = {
    "demo-spmv": "RaceToZero.N03.checkN03_full_sound",
    "demo-causal": "RaceToZero.A01Tutorial.checkBands_sound",
    "demo-ternary": "RaceToZero.M03.checkM03_sound",
    "a01-training-tile": "RaceToZero.A01Training.checkA01Training_sound",
    "n03-competitive-v2": "RaceToZero.N03Competitive.checkCase_sound",
    "o02-topk-v1": "RaceToZero.O02TopK.checkO02Case_sound",
}


class ValidationError(ValueError):
    """Raised when candidate JSON violates strict structural or safety bounds."""


class HistoricalToolchainError(ValueError):
    """Raised when a certificate toolchain is unknown or mismatches the active toolchain."""


_TOOLCHAIN_REGISTRY_PATH = _LEAN_DIR / "toolchain_registry.json"


def load_toolchain_registry(registry_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Load the immutable Lean toolchain continuity registry."""
    path = pathlib.Path(registry_path) if registry_path is not None else _TOOLCHAIN_REGISTRY_PATH
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema_version") != "rtz-lean-toolchain-registry-v1":
        raise HistoricalToolchainError(f"Invalid toolchain registry schema at {path}.")
    return data


def resolve_historical_toolchain(
    certificate_toolchain: str,
    *,
    active_toolchain: str | None = None,
    registry_path: pathlib.Path | None = None,
    allow_silent_migration: bool = False,
) -> dict[str, Any]:
    """Resolve the exact pinned Lean toolchain required to replay a historical certificate.

    Refuses unknown toolchains and unconditionally forbids silent migration or
    reinterpretation across Lean versions (e.g., `v4.14.0` vs `v4.36.0`).
    """
    if type(allow_silent_migration) is not bool:
        raise HistoricalToolchainError(
            f"allow_silent_migration must be a strict bool (got {type(allow_silent_migration).__name__})."
        )
    if allow_silent_migration:
        raise HistoricalToolchainError(
            "Silent migration between Lean toolchains is unconditionally forbidden; "
            "replay historical certificates with their exact pinned toolchain."
        )
    if type(certificate_toolchain) is not str or not certificate_toolchain.strip():
        raise HistoricalToolchainError("certificate_toolchain must be a non-empty string.")
    cert_tc = certificate_toolchain.strip()

    registry = load_toolchain_registry(registry_path)
    eff_active = (
        str(active_toolchain).strip()
        if active_toolchain is not None
        else str(registry.get("active_toolchain", "")).strip()
    )

    matched: dict[str, Any] | None = None
    for epoch in registry.get("epochs", []):
        if isinstance(epoch, dict) and epoch.get("toolchain") == cert_tc:
            matched = epoch
            break

    if matched is None:
        raise HistoricalToolchainError(
            f"Unknown historical Lean toolchain {cert_tc!r}; failing closed."
        )
    if eff_active and eff_active != cert_tc:
        raise HistoricalToolchainError(
            f"Toolchain mismatch: certificate requires exact toolchain {cert_tc!r} "
            f"(epoch={matched.get('epoch_id')}), but active toolchain is {eff_active!r}. "
            "Silent migration is forbidden (requires_exact_toolchain=True)."
        )

    return {
        "toolchain": cert_tc,
        "epoch_id": matched.get("epoch_id"),
        "lean_version": matched.get("lean_version"),
        "tarball_url": matched.get("tarball_url"),
        "tarball_sha256": matched.get("tarball_sha256"),
        "silent_migration_allowed": False,
        "requires_exact_toolchain": True,
        "active_toolchain": eff_active,
        "matched_active": eff_active == cert_tc,
    }


def _load_check_axioms():
    spec = importlib.util.spec_from_file_location("rtz_check_axioms", _CHECK_AXIOMS_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {_CHECK_AXIOMS_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_CHECK_AXIOMS = _load_check_axioms()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _check_json_depth(text: str, max_depth: int) -> None:
    """Pre-scan JSON text outside strings to reject excessive nesting safely."""
    depth = 0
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
        elif ch in "{[":
            depth += 1
            if depth > max_depth:
                raise ValidationError(f"JSON nesting depth exceeds limit ({max_depth}).")
        elif ch in "}]":
            depth = max(0, depth - 1)


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ValidationError(f"Duplicate JSON key rejected: {key!r}.")
        obj[key] = val
    return obj


def _reject_float(token: str) -> Any:
    raise ValidationError(f"Floating-point value rejected in discrete plan: {token!r}.")


def _reject_constant(token: str) -> Any:
    raise ValidationError(f"Non-standard JSON constant rejected: {token!r}.")


def parse_bounded_json(raw_bytes: bytes) -> dict[str, Any]:
    """Parse strictly bounded UTF-8 JSON object without duplicates or floats."""
    if not isinstance(raw_bytes, (bytes, bytearray)):
        raise ValidationError("Input payload must be bytes.")
    if len(raw_bytes) == 0:
        raise ValidationError("Input payload is empty.")
    if len(raw_bytes) > MAX_PAYLOAD_BYTES:
        raise ValidationError(
            f"Payload size {len(raw_bytes)} bytes exceeds limit ({MAX_PAYLOAD_BYTES})."
        )
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValidationError(f"Invalid UTF-8 payload: {exc}.") from exc

    _check_json_depth(text, MAX_JSON_DEPTH)

    try:
        data = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
    except ValidationError:
        raise
    except (json.JSONDecodeError, RecursionError) as exc:
        raise ValidationError(f"Malformed JSON: {exc}.") from exc

    if not isinstance(data, dict):
        raise ValidationError("Top-level JSON value must be an object.")
    return data


def _require_strict_int(value: Any, lo: int, hi: int, label: str) -> int:
    if type(value) is not int:
        raise ValidationError(f"{label} must be an integer (got {type(value).__name__}).")
    if value < lo or value > hi:
        raise ValidationError(f"{label} value {value} out of bounds [{lo}, {hi}].")
    return value


def _require_exact_keys(
    obj: Any,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
    label: str = "object",
) -> dict[str, Any]:
    if not isinstance(obj, dict):
        raise ValidationError(f"{label} must be a JSON object.")
    allowed = required | optional
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise ValidationError(f"Unknown key(s) in {label}: {', '.join(repr(k) for k in unknown)}.")
    missing = sorted(required - keys)
    if missing:
        raise ValidationError(f"Missing required key(s) in {label}: {', '.join(repr(k) for k in missing)}.")
    return obj


# --- Deterministic reference evaluators (cross-checked by Lean kernel) ---

def _n03_eval(order: list[int]) -> tuple[bool, int, str | None]:
    if len(order) != 8 or any(r >= 8 for r in order) or sorted(order) != list(range(8)):
        return False, 0, "Plan must be a permutation of 0..7."
    cache: list[int] = []
    misses = 0
    for r in order:
        for b in _N03_ROWS[r]:
            if b in cache:
                cache.remove(b)
                cache.insert(0, b)
            else:
                misses += 1
                cache.insert(0, b)
                cache = cache[:_N03_CACHE_CAPACITY]
    return True, misses, None


def _a01_tutorial_eval(heights: list[int]) -> tuple[bool, int, str | None]:
    end = 0
    slots = 0
    for h in heights:
        end += h
        slots += h * end
    if len(heights) > _A01_TUTORIAL_MAX_BANDS:
        return False, slots, f"Band count {len(heights)} exceeds limit ({_A01_TUTORIAL_MAX_BANDS})."
    for h in heights:
        if h not in _A01_TUTORIAL_ALLOWED_HEIGHTS:
            return False, slots, f"Disallowed band height {h}; expected 16, 32, or 64."
    if end != _A01_TUTORIAL_SEQ_LEN:
        return False, slots, f"Band heights sum to {end}, expected {_A01_TUTORIAL_SEQ_LEN}."
    return True, slots, None


def _m03_eval(ops: list[tuple[str, int, int]], out: list[int]) -> tuple[bool, int, str | None]:
    cost = len(ops)
    if cost > _M03_MAX_OPS:
        return False, cost, f"Operation count {cost} exceeds limit ({_M03_MAX_OPS})."
    if len(out) != _M03_NUM_OUTPUTS:
        return False, cost, f"Output length {len(out)} must equal {_M03_NUM_OUTPUTS}."
    regs: list[list[int]] = [
        [1 if j == i else 0 for j in range(_M03_NUM_INPUTS)]
        for i in range(_M03_NUM_INPUTS)
    ]
    for idx, (kind, left, right) in enumerate(ops):
        cur = _M03_NUM_INPUTS + idx
        if left >= cur or right >= cur:
            return False, cost, f"Op {idx} references non-earlier register ({left}, {right} >= {cur})."
        if kind == "add":
            regs.append([regs[left][j] + regs[right][j] for j in range(_M03_NUM_INPUTS)])
        else:
            regs.append([regs[left][j] - regs[right][j] for j in range(_M03_NUM_INPUTS)])
    for oi, reg_idx in enumerate(out):
        if reg_idx >= len(regs):
            return False, cost, f"Output {oi} references out-of-range register {reg_idx}."
        if tuple(regs[reg_idx]) != _M03_W[oi]:
            return False, cost, f"Output {oi} (register {reg_idx}) does not match row {oi} of W."
    return True, cost, None


def _tri(n: int) -> int:
    return n * (n + 1) // 2


def _tile_causal_pairs(t: dict[str, int]) -> int:
    q0, q1, k0, k1 = t["q_start"], t["q_end"], t["k_start"], t["k_end"]
    if q1 <= q0 or k1 <= k0:
        return 0
    a = max(q0, k0) - k0
    b = min(q1, k1) - k0
    diag = (_tri(b) - _tri(a)) if a < b else 0
    fs = max(q0, k1)
    full = (q1 - fs) * (k1 - k0) if fs < q1 else 0
    return diag + full


def _tiles_disjoint(a: dict[str, int], b: dict[str, int]) -> bool:
    return (
        a["q_end"] <= b["q_start"]
        or b["q_end"] <= a["q_start"]
        or a["k_end"] <= b["k_start"]
        or b["k_end"] <= a["k_start"]
    )


def _check_tile_set(
    tiles: list[dict[str, int]],
    tile_m: int,
    tile_n: int,
    seq_len: int,
    head_dim: int,
    mem_cap: int,
    order: str,
    label: str,
) -> tuple[bool, str | None]:
    for i, t in enumerate(tiles):
        q0, q1, k0, k1 = t["q_start"], t["q_end"], t["k_start"], t["k_end"]
        m, n = q1 - q0, k1 - k0
        if q0 >= q1 or k0 >= k1:
            return False, f"{label}[{i}] has empty extent."
        if q1 > seq_len or k1 > seq_len:
            return False, f"{label}[{i}] exceeds seqLen {seq_len}."
        if k0 >= q1:
            return False, f"{label}[{i}] is strictly masked (k_start >= q_end)."
        if m not in _A01_TRAINING_ALLOWED_DIMS or n not in _A01_TRAINING_ALLOWED_DIMS:
            return False, f"{label}[{i}] dimensions ({m}, {n}) not in {{16, 32, 64}}."
        if m > tile_m or n > tile_n:
            return False, f"{label}[{i}] exceeds declared tile ({tile_m}, {tile_n})."
        work_bytes = 2 * m * head_dim + 4 * n * head_dim + 4 * m * n
        if work_bytes > mem_cap:
            return False, f"{label}[{i}] working SRAM {work_bytes} exceeds cap {mem_cap}."
    for i in range(len(tiles)):
        for j in range(i + 1, len(tiles)):
            a, b = tiles[i], tiles[j]
            if not _tiles_disjoint(a, b):
                return False, f"{label} tiles {i} and {j} overlap."
            if order == "k_major":
                if a["q_start"] < b["q_end"] and b["q_start"] < a["q_end"]:
                    if a["k_end"] > b["k_start"]:
                        return False, f"{label} tiles {i} and {j} violate k_major order."
            else:
                if a["k_start"] < b["k_end"] and b["k_start"] < a["k_end"]:
                    if a["q_end"] > b["q_start"]:
                        return False, f"{label} tiles {i} and {j} violate q_major order."
    covered = sum(_tile_causal_pairs(t) for t in tiles)
    target = _tri(seq_len)
    if covered != target:
        return False, f"{label} causal pair count {covered} does not equal {target}."
    return True, None


def _a01_training_eval(plan: dict[str, Any]) -> tuple[bool, int, str | None]:
    spec = _A01_TRAINING_SPEC
    tile_m = plan["tile_m"]
    tile_n = plan["tile_n"]
    fwd = plan["fwd_tiles"]
    bwd = plan["bwd_tiles"]
    recompute = plan["recompute_forward_scores"]
    bwd_order = plan["bwd_order"]

    fwd_slots = sum((t["q_end"] - t["q_start"]) * (t["k_end"] - t["k_start"]) for t in fwd)
    bwd_slots = sum((t["q_end"] - t["q_start"]) * (t["k_end"] - t["k_start"]) for t in bwd)
    bwd_factor = 5 if recompute else 4
    cost = (
        spec["batch"]
        * spec["heads"]
        * (2 * fwd_slots * spec["headDim"] + bwd_factor * bwd_slots * spec["headDim"])
    )

    if tile_m not in _A01_TRAINING_ALLOWED_DIMS or tile_n not in _A01_TRAINING_ALLOWED_DIMS:
        return False, cost, "tile_m and tile_n must be in {16, 32, 64}."
    if len(fwd) + len(bwd) > spec["maxLaunches"]:
        return False, cost, f"Launch count {len(fwd) + len(bwd)} exceeds cap {spec['maxLaunches']}."
    ok, err = _check_tile_set(
        fwd, tile_m, tile_n, spec["seqLen"], spec["headDim"], spec["memCapBytes"], "k_major", "fwd_tiles"
    )
    if not ok:
        return False, cost, err
    ok, err = _check_tile_set(
        bwd, tile_m, tile_n, spec["seqLen"], spec["headDim"], spec["memCapBytes"], bwd_order, "bwd_tiles"
    )
    if not ok:
        return False, cost, err
    return True, cost, None


# --- Strict per-race plan validation & data-only Lean snippet emission ---

def _validate_and_build_snippet(
    race_id: str,
    spec_version: int,
    raw_plan: Any,
) -> tuple[dict[str, Any], bool, int, str | None, str, list[str]]:
    expected_sv = 2 if race_id == "n03-competitive-v2" else 1
    if spec_version != expected_sv:
        raise ValidationError(f"Unsupported spec_version {spec_version}; expected {expected_sv}.")

    if race_id == "demo-spmv":
        plan = _require_exact_keys(raw_plan, frozenset({"order"}), label="plan")
        raw_order = plan["order"]
        if not isinstance(raw_order, list) or len(raw_order) > 32:
            raise ValidationError("plan.order must be a list of at most 32 integers.")
        order = [_require_strict_int(v, 0, 1000, f"plan.order[{i}]") for i, v in enumerate(raw_order)]
        canonical = {"order": order}
        ok, cost, err = _n03_eval(order)
        list_lit = "[" + ", ".join(str(v) for v in order) + "]"
        if ok:
            snippet = "\n".join([
                "import RaceToZero.N03",
                f"def replayPlan : List Nat := {list_lit}",
                f"theorem replay_check : RaceToZero.N03.checkN03 replayPlan {cost} = true := by decide",
                "#print axioms replay_check",
                "#print axioms RaceToZero.N03.checkN03_full_sound",
                "",
            ])
            required = ["replay_check", "RaceToZero.N03.checkN03_full_sound"]
        else:
            snippet = "\n".join([
                "import RaceToZero.N03",
                f"def replayPlan : List Nat := {list_lit}",
                "theorem replay_check : RaceToZero.N03.isPerm8 replayPlan = false := by decide",
                "#print axioms replay_check",
                "#print axioms RaceToZero.N03.checkN03_full_sound",
                "",
            ])
            required = ["replay_check", "RaceToZero.N03.checkN03_full_sound"]
        return canonical, ok, cost, err, snippet, required

    if race_id == "demo-causal":
        plan = _require_exact_keys(raw_plan, frozenset({"heights"}), label="plan")
        raw_heights = plan["heights"]
        if not isinstance(raw_heights, list) or len(raw_heights) > 64:
            raise ValidationError("plan.heights must be a list of at most 64 integers.")
        heights = [
            _require_strict_int(v, 0, 4096, f"plan.heights[{i}]")
            for i, v in enumerate(raw_heights)
        ]
        canonical = {"heights": heights}
        ok, cost, err = _a01_tutorial_eval(heights)
        list_lit = "[" + ", ".join(str(v) for v in heights) + "]"
        expected_bool = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.A01Tutorial",
            f"def replayHeights : List Nat := {list_lit}",
            f"theorem replay_check : RaceToZero.A01Tutorial.checkBands replayHeights {cost} = {expected_bool} := by decide",
            "#print axioms replay_check",
            "#print axioms RaceToZero.A01Tutorial.checkBands_sound",
            "",
        ])
        return canonical, ok, cost, err, snippet, ["replay_check", "RaceToZero.A01Tutorial.checkBands_sound"]

    if race_id == "demo-ternary":
        plan = _require_exact_keys(raw_plan, frozenset({"ops", "out"}), label="plan")
        raw_ops = plan["ops"]
        raw_out = plan["out"]
        if not isinstance(raw_ops, list) or len(raw_ops) > 128:
            raise ValidationError("plan.ops must be a list of at most 128 instructions.")
        if not isinstance(raw_out, list) or len(raw_out) > 32:
            raise ValidationError("plan.out must be a list of at most 32 integers.")
        ops: list[tuple[str, int, int]] = []
        for i, item in enumerate(raw_ops):
            if not isinstance(item, list) or len(item) != 3:
                raise ValidationError(f"plan.ops[{i}] must be a 3-element list [op, left, right].")
            kind = item[0]
            if type(kind) is not str or kind not in _OP_KIND_LEAN:
                raise ValidationError(f"plan.ops[{i}][0] must be 'add' or 'sub'.")
            left = _require_strict_int(item[1], 0, 1000, f"plan.ops[{i}][1]")
            right = _require_strict_int(item[2], 0, 1000, f"plan.ops[{i}][2]")
            ops.append((kind, left, right))
        out = [_require_strict_int(v, 0, 1000, f"plan.out[{i}]") for i, v in enumerate(raw_out)]
        canonical = {"ops": [[k, l, r] for k, l, r in ops], "out": out}
        ok, cost, err = _m03_eval(ops, out)
        ops_lit = "[" + ", ".join(
            f"RaceToZero.M03.Op.mk {_OP_KIND_LEAN[k]} {l} {r}"
            for k, l, r in ops
        ) + "]"
        out_lit = "[" + ", ".join(str(v) for v in out) + "]"
        expected_bool = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.M03",
            f"def replayProg : RaceToZero.M03.Prog := {{ ops := {ops_lit}, out := {out_lit} }}",
            f"theorem replay_check : RaceToZero.M03.checkM03 replayProg {cost} = {expected_bool} := by decide",
            "#print axioms replay_check",
            "#print axioms RaceToZero.M03.checkM03_sound",
            "",
        ])
        return canonical, ok, cost, err, snippet, ["replay_check", "RaceToZero.M03.checkM03_sound"]

    if race_id == "a01-training-tile":
        plan = _require_exact_keys(
            raw_plan,
            frozenset({
                "tile_m",
                "tile_n",
                "fwd_tiles",
                "bwd_tiles",
                "recompute_forward_scores",
                "bwd_order",
            }),
            label="plan",
        )
        tile_m = _require_strict_int(plan["tile_m"], 0, 512, "plan.tile_m")
        tile_n = _require_strict_int(plan["tile_n"], 0, 512, "plan.tile_n")
        recompute = plan["recompute_forward_scores"]
        if type(recompute) is not bool:
            raise ValidationError("plan.recompute_forward_scores must be a boolean.")
        bwd_order = plan["bwd_order"]
        if type(bwd_order) is not str or bwd_order not in _BWD_ORDER_LEAN:
            raise ValidationError("plan.bwd_order must be 'k_major' or 'q_major'.")

        def _parse_tiles(raw_tiles: Any, label: str) -> list[dict[str, int]]:
            if not isinstance(raw_tiles, list) or len(raw_tiles) > 4096:
                raise ValidationError(f"{label} must be a list of at most 4096 tile objects.")
            parsed_tiles: list[dict[str, int]] = []
            for i, rt in enumerate(raw_tiles):
                t = _require_exact_keys(
                    rt,
                    frozenset({"q_start", "q_end", "k_start", "k_end"}),
                    label=f"{label}[{i}]",
                )
                parsed_tiles.append({
                    "q_start": _require_strict_int(t["q_start"], 0, 4096, f"{label}[{i}].q_start"),
                    "q_end": _require_strict_int(t["q_end"], 0, 4096, f"{label}[{i}].q_end"),
                    "k_start": _require_strict_int(t["k_start"], 0, 4096, f"{label}[{i}].k_start"),
                    "k_end": _require_strict_int(t["k_end"], 0, 4096, f"{label}[{i}].k_end"),
                })
            return parsed_tiles

        fwd_tiles = _parse_tiles(plan["fwd_tiles"], "plan.fwd_tiles")
        bwd_tiles = _parse_tiles(plan["bwd_tiles"], "plan.bwd_tiles")
        canonical = {
            "tile_m": tile_m,
            "tile_n": tile_n,
            "fwd_tiles": fwd_tiles,
            "bwd_tiles": bwd_tiles,
            "recompute_forward_scores": recompute,
            "bwd_order": bwd_order,
        }
        ok, cost, err = _a01_training_eval(canonical)

        def _tile_lit(tiles: list[dict[str, int]]) -> str:
            return "[" + ", ".join(
                f"{{ qStart := {t['q_start']}, qEnd := {t['q_end']}, "
                f"kStart := {t['k_start']}, kEnd := {t['k_end']} }}"
                for t in tiles
            ) + "]"

        recomp_lit = "true" if recompute else "false"
        expected_bool = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.A01Training",
            "def replayPlan : RaceToZero.A01Training.A01Plan :=",
            f"  {{ tileM := {tile_m}, tileN := {tile_n},",
            f"    fwdTiles := {_tile_lit(fwd_tiles)},",
            f"    bwdTiles := {_tile_lit(bwd_tiles)},",
            f"    recomputeForwardScores := {recomp_lit},",
            f"    bwdOrder := {_BWD_ORDER_LEAN[bwd_order]} }}",
            f"theorem replay_check : RaceToZero.A01Training.checkA01Training "
            f"RaceToZero.A01Training.a01_1Spec replayPlan {cost} = {expected_bool} := by decide",
            "#print axioms replay_check",
            "#print axioms RaceToZero.A01Training.checkA01Training_sound",
            "",
        ])
        return canonical, ok, cost, err, snippet, [
            "replay_check",
            "RaceToZero.A01Training.checkA01Training_sound",
        ]

    if race_id == "n03-competitive-v2":
        from checkers.families.permutation_cache import (
            PermutationCacheCase,
            PermutationCacheChecker,
        )

        plan = _require_exact_keys(raw_plan, frozenset({"case_id", "order"}), label="plan")
        case_id = plan["case_id"]
        if type(case_id) is not str or case_id not in _N03_V2_SPECS:
            raise ValidationError(
                f"plan.case_id must be one of {sorted(_N03_V2_SPECS)}; got {case_id!r}."
            )
        spec = _N03_V2_SPECS[case_id]
        raw_order = plan["order"]
        if not isinstance(raw_order, list) or len(raw_order) > 128:
            raise ValidationError("plan.order must be a list of at most 128 integers.")
        order = [
            _require_strict_int(v, 0, 1024, f"plan.order[{i}]")
            for i, v in enumerate(raw_order)
        ]
        canonical = {"case_id": case_id, "order": order}
        checker = PermutationCacheChecker()
        pcase = PermutationCacheCase(
            race_id="N03",
            case_id=case_id,
            num_rows=spec["num_rows"],
            cache_capacity=spec["cache_capacity"],
            perm_table_blocks=spec["perm_table_blocks"],
            restore_rows_per_block=spec["restore_rows_per_block"],
            rows=spec["rows"],
        )
        res = checker.verify_case(pcase, order)
        ok = res.valid
        cost = res.cost if res.cost is not None else 0
        err = res.error
        list_lit = "[" + ", ".join(str(v) for v in order) + "]"
        expected_bool = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.N03Competitive",
            f"def replayOrder : List Nat := {list_lit}",
            f"theorem replay_check : RaceToZero.N03Competitive.checkCase {spec['lean_spec']} replayOrder {cost} = {expected_bool} := by decide",
            "#print axioms replay_check",
            "#print axioms RaceToZero.N03Competitive.checkCase_sound",
            "",
        ])
        return canonical, ok, cost, err, snippet, [
            "replay_check",
            "RaceToZero.N03Competitive.checkCase_sound",
        ]

    if race_id == "o02-topk-v1":
        from checkers.families.comparator_network import (
            ComparatorCase,
            ComparatorNetworkChecker,
        )

        plan = _require_exact_keys(
            raw_plan,
            frozenset({"case_id", "wires", "cert_nodes"}),
            label="plan",
        )
        case_id = plan["case_id"]
        if type(case_id) is not str or case_id not in _O02_V1_SPECS:
            raise ValidationError(
                f"plan.case_id must be one of {sorted(_O02_V1_SPECS)}; got {case_id!r}."
            )
        spec = _O02_V1_SPECS[case_id]
        raw_wires = plan["wires"]
        if not isinstance(raw_wires, list) or len(raw_wires) > spec["max_comparators"]:
            raise ValidationError(
                f"plan.wires must be a list of at most {spec['max_comparators']} pairs."
            )
        wires: list[list[int]] = []
        for idx, pair in enumerate(raw_wires):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValidationError(f"plan.wires[{idx}] must be [i, j].")
            a = _require_strict_int(pair[0], 0, spec["width"] - 1, f"plan.wires[{idx}][0]")
            b = _require_strict_int(pair[1], 0, spec["width"] - 1, f"plan.wires[{idx}][1]")
            wires.append([a, b])

        raw_nodes = plan["cert_nodes"]
        if not isinstance(raw_nodes, list) or len(raw_nodes) > 64:
            raise ValidationError("plan.cert_nodes must be a list of 0..64 DAG nodes.")

        def _pairs_lit(ps: list[list[int]]) -> str:
            return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"

        if len(raw_nodes) == 0:
            # Unrestricted Hamming-weight <= k verification (zero split-merge restriction!)
            if case_id != "O02-1":
                raise ValidationError(
                    f"Direct Hamming-weight <= k Lean replay is enabled for O02-1; case {case_id} requires cert_nodes."
                )
            import itertools
            w_n = spec["width"]
            w_k = spec["top_k"]
            wires_ok = all(0 <= a < b < w_n for a, b in wires) and len(wires) <= spec["max_comparators"]
            cex_vec: list[int] | None = None
            err = None
            if not wires_ok:
                err = "Wire out of bounds or not strictly ascending."
            else:
                for weight in range(w_k + 1):
                    for ones_pos in itertools.combinations(range(w_n), weight):
                        bs = [0] * w_n
                        for p in ones_pos:
                            bs[p] = 1
                        cur = list(bs)
                        for a, b in wires:
                            if cur[a] == 0 and cur[b] == 1:
                                cur[a], cur[b] = 1, 0
                        if cur[:w_k] != [1] * weight + [0] * (w_k - weight):
                            cex_vec = bs
                            err = f"Network failed Hamming-weight <= {w_k} top-k check on counterexample {bs}."
                            break
                    if cex_vec is not None:
                        break
            ok = wires_ok and (cex_vec is None)
            cost = len(wires)
            canonical = {"case_id": case_id, "wires": wires, "cert_nodes": []}
            if ok:
                snippet = "\n".join([
                    "import RaceToZero.O02TopK",
                    "open RaceToZero.Families.ComparatorNetwork",
                    "set_option maxHeartbeats 16000000",
                    "set_option maxRecDepth 65536",
                    f"def replayNet : List (Nat × Nat) := {_pairs_lit(wires)}",
                    f"theorem replay_check : checkTopKHammingLeK {w_n} {w_k} {spec['max_comparators']} replayNet {cost} = true := by decide",
                    "#print axioms replay_check",
                    "#print axioms RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                    "",
                ])
                return canonical, True, cost, None, snippet, [
                    "replay_check",
                    "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                ]
            if cex_vec is not None:
                cex_lit = "[" + ", ".join("true" if v else "false" for v in cex_vec) + "]"
                snippet = "\n".join([
                    "import RaceToZero.O02TopK",
                    "open RaceToZero.Families.ComparatorNetwork",
                    f"def replayNet : List (Nat × Nat) := {_pairs_lit(wires)}",
                    f"def cexVec : List Bool := {cex_lit}",
                    "set_option maxRecDepth 8192 in",
                    f"theorem replay_check : ((applyNetBool replayNet cexVec).take {w_k} == expectedTopKBool {w_k} (countTrue cexVec)) = false := by decide",
                    "#print axioms replay_check",
                    "#print axioms RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                    "",
                ])
            else:
                snippet = "\n".join([
                    "import RaceToZero.O02TopK",
                    "open RaceToZero.Families.ComparatorNetwork",
                    f"def replayNet : List (Nat × Nat) := {_pairs_lit(wires)}",
                    f"theorem replay_check : validNetwork {w_n} {spec['max_comparators']} replayNet = false := by decide",
                    "#print axioms replay_check",
                    "#print axioms RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                    "",
                ])
            return canonical, False, cost, err, snippet, [
                "replay_check",
                "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
            ]

        # Reconstruct nested cert dict + emit deduplicated Lean defs/lemmas (fast kernel replay!)
        parsed_nodes: list[dict[str, Any]] = []
        nested_nodes: list[dict[str, Any]] = []
        for idx, rn in enumerate(raw_nodes):
            if not isinstance(rn, dict) or "kind" not in rn:
                raise ValidationError(f"plan.cert_nodes[{idx}] must be an object with 'kind'.")
            kind = rn["kind"]
            if kind == "leaf":
                nd = _require_exact_keys(rn, frozenset({"kind", "width", "k", "wires"}), label=f"cert_nodes[{idx}]")
                w = _require_strict_int(nd["width"], 1, 8, f"cert_nodes[{idx}].width")
                k = _require_strict_int(nd["k"], 1, w, f"cert_nodes[{idx}].k")
                rw = nd["wires"]
                if not isinstance(rw, list) or len(rw) > 64:
                    raise ValidationError(f"cert_nodes[{idx}].wires exceeds bound.")
                ws = [
                    [
                        _require_strict_int(p[0], 0, w - 1, f"cert_nodes[{idx}].wires[{j}][0]"),
                        _require_strict_int(p[1], 0, w - 1, f"cert_nodes[{idx}].wires[{j}][1]"),
                    ]
                    for j, p in enumerate(rw)
                    if isinstance(p, list) and len(p) == 2
                ]
                if len(ws) != len(rw):
                    raise ValidationError(f"cert_nodes[{idx}].wires entries must be [i, j].")
                node_clean = {"kind": "leaf", "width": w, "k": k, "wires": ws}
                parsed_nodes.append(node_clean)
                nested_nodes.append(node_clean)
            elif kind == "extract_max":
                nd = _require_exact_keys(rn, frozenset({"kind", "width", "k"}), label=f"cert_nodes[{idx}]")
                w = _require_strict_int(nd["width"], 1, 64, f"cert_nodes[{idx}].width")
                k = _require_strict_int(nd["k"], 1, w, f"cert_nodes[{idx}].k")
                node_clean = {"kind": "extract_max", "width": w, "k": k}
                parsed_nodes.append(node_clean)
                nested_nodes.append(node_clean)
            elif kind == "split_merge":
                nd = _require_exact_keys(
                    rn,
                    frozenset({"kind", "left", "right", "k", "merge_wires"}),
                    label=f"cert_nodes[{idx}]",
                )
                l_idx = _require_strict_int(nd["left"], 0, idx - 1, f"cert_nodes[{idx}].left")
                r_idx = _require_strict_int(nd["right"], 0, idx - 1, f"cert_nodes[{idx}].right")
                k = _require_strict_int(nd["k"], 1, 64, f"cert_nodes[{idx}].k")
                rmw = nd["merge_wires"]
                if not isinstance(rmw, list) or len(rmw) > 128:
                    raise ValidationError(f"cert_nodes[{idx}].merge_wires exceeds bound.")
                mws = [
                    [
                        _require_strict_int(p[0], 0, 63, f"cert_nodes[{idx}].merge_wires[{j}][0]"),
                        _require_strict_int(p[1], 0, 63, f"cert_nodes[{idx}].merge_wires[{j}][1]"),
                    ]
                    for j, p in enumerate(rmw)
                    if isinstance(p, list) and len(p) == 2
                ]
                if len(mws) != len(rmw):
                    raise ValidationError(f"cert_nodes[{idx}].merge_wires entries must be [i, j].")
                parsed_nodes.append({
                    "kind": "split_merge", "left": l_idx, "right": r_idx, "k": k, "merge_wires": mws
                })
                nested_nodes.append({
                    "kind": "split_merge",
                    "left": nested_nodes[l_idx],
                    "right": nested_nodes[r_idx],
                    "k": k,
                    "merge_wires": mws,
                })
            elif kind == "partition_merge":
                nd = _require_exact_keys(
                    rn,
                    frozenset({"kind", "left", "right", "left_wires", "right_wires", "k", "merge_wires"}),
                    label=f"cert_nodes[{idx}]",
                )
                l_idx = _require_strict_int(nd["left"], 0, idx - 1, f"cert_nodes[{idx}].left")
                r_idx = _require_strict_int(nd["right"], 0, idx - 1, f"cert_nodes[{idx}].right")
                k = _require_strict_int(nd["k"], 1, 64, f"cert_nodes[{idx}].k")
                rlw = nd["left_wires"]
                rrw = nd["right_wires"]
                if not isinstance(rlw, list) or not isinstance(rrw, list) or len(rlw) > 64 or len(rrw) > 64:
                    raise ValidationError(f"cert_nodes[{idx}] left_wires/right_wires exceed bound.")
                lw = [_require_strict_int(v, 0, 63, f"cert_nodes[{idx}].left_wires[{j}]") for j, v in enumerate(rlw)]
                rw = [_require_strict_int(v, 0, 63, f"cert_nodes[{idx}].right_wires[{j}]") for j, v in enumerate(rrw)]
                rmw = nd["merge_wires"]
                if not isinstance(rmw, list) or len(rmw) > 128:
                    raise ValidationError(f"cert_nodes[{idx}].merge_wires exceeds bound.")
                mws = [
                    [
                        _require_strict_int(p[0], 0, 63, f"cert_nodes[{idx}].merge_wires[{j}][0]"),
                        _require_strict_int(p[1], 0, 63, f"cert_nodes[{idx}].merge_wires[{j}][1]"),
                    ]
                    for j, p in enumerate(rmw)
                    if isinstance(p, list) and len(p) == 2
                ]
                if len(mws) != len(rmw):
                    raise ValidationError(f"cert_nodes[{idx}].merge_wires entries must be [i, j].")
                parsed_nodes.append({
                    "kind": "partition_merge",
                    "left": l_idx,
                    "right": r_idx,
                    "left_wires": lw,
                    "right_wires": rw,
                    "k": k,
                    "merge_wires": mws,
                })
                nested_nodes.append({
                    "kind": "partition_merge",
                    "left": nested_nodes[l_idx],
                    "right": nested_nodes[r_idx],
                    "left_wires": lw,
                    "right_wires": rw,
                    "k": k,
                    "merge_wires": mws,
                })
            else:
                raise ValidationError(f"Unknown cert_nodes[{idx}].kind: {kind!r}.")

        canonical = {"case_id": case_id, "wires": wires, "cert_nodes": parsed_nodes}
        checker = ComparatorNetworkChecker()
        ccase = ComparatorCase(
            race_id="O02",
            case_id=case_id,
            width=spec["width"],
            top_k=spec["top_k"],
            max_comparators=spec["max_comparators"],
            mode="topk",
        )
        res = checker.verify_case(ccase, {"wires": wires, "certificate": nested_nodes[-1]})
        ok = res.valid
        cost = res.cost if res.cost is not None else len(wires)
        err = res.error

        def _pairs_lit(ps: list[list[int]]) -> str:
            return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"

        def _nats_lit(ns: list[int]) -> str:
            return "[" + ", ".join(str(x) for x in ns) + "]"

        lean_lines: list[str] = [
            "import RaceToZero.O02TopK",
            "open RaceToZero.Families.ComparatorNetwork",
            "private theorem sm_ok (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat))",
            "    (hk : k ≤ l.width + r.width) (hk1 : l.outK = min k l.width) (hk2 : r.outK = min k r.width)",
            "    (hl : l.check = true) (hr : r.check = true)",
            "    (hmw : mw.all (validWire (l.outK + r.outK)) = true)",
            "    (hm : checkMergeTopK01 l.outK r.outK (min k (l.width + r.width)) mw = true) :",
            "    (TopKCert.splitMerge l r k mw).check = true := by",
            "  simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]",
            "  exact ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hl⟩, hr⟩, hmw⟩, hm⟩",
            "private theorem pm_ok (lw rw : List Nat) (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat))",
            "    (hk : k ≤ l.width + r.width)",
            "    (hlw : lw.length = l.width) (hrw : rw.length = r.width)",
            "    (hincL : strictlyIncreasingB (l.width + r.width) lw = true)",
            "    (hincR : strictlyIncreasingB (l.width + r.width) rw = true)",
            "    (hpart : mergeSorted lw rw = List.range (l.width + r.width))",
            "    (hincS : strictlyIncreasingB (l.width + r.width) (mergeSorted (lw.take l.outK) (rw.take r.outK)) = true)",
            "    (hpref : (mergeSorted (lw.take l.outK) (rw.take r.outK)).take (min k (l.width + r.width)) = List.range (min k (l.width + r.width)))",
            "    (hk1 : l.outK = min k l.width) (hk2 : r.outK = min k r.width)",
            "    (hl : l.check = true) (hr : r.check = true)",
            "    (hmw : mw.all (validWire (l.outK + r.outK)) = true)",
            "    (hm : checkPartitionMergeTopK01 (lw.take l.outK) (rw.take r.outK) (min k (l.width + r.width)) mw = true) :",
            "    (TopKCert.partitionMerge lw rw l r k mw).check = true := by",
            "  simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]",
            "  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hlw⟩, hrw⟩, hincL⟩, hincR⟩, hpart⟩, hincS⟩, hpref⟩, hk1⟩, hk2⟩, hl⟩, hr⟩, hmw⟩, hm⟩",
        ]
        # Track node width & outK for compositional lemma generation
        widths: list[int] = []
        out_ks: list[int] = []
        for idx, nd in enumerate(parsed_nodes):
            if nd["kind"] == "leaf":
                widths.append(nd["width"])
                out_ks.append(min(nd["k"], nd["width"]))
                lean_lines.append(
                    f"def node{idx} : TopKCert := .leaf {nd['width']} {nd['k']} {_pairs_lit(nd['wires'])}"
                )
                if ok:
                    if nd["width"] >= 7:
                        lean_lines.append("set_option maxRecDepth 16384 in")
                    lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true := by decide")
            elif nd["kind"] == "extract_max":
                widths.append(nd["width"])
                out_ks.append(min(nd["k"], nd["width"]))
                lean_lines.append(f"def node{idx} : TopKCert := .extractMax {nd['width']} {nd['k']}")
                if ok:
                    lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true := by decide")
            elif nd["kind"] == "split_merge":
                li, ri = nd["left"], nd["right"]
                w_tot = widths[li] + widths[ri]
                ok_tot = min(nd["k"], w_tot)
                widths.append(w_tot)
                out_ks.append(ok_tot)
                k1, k2 = out_ks[li], out_ks[ri]
                lean_lines.append(f"def mw{idx} : List (Nat × Nat) := {_pairs_lit(nd['merge_wires'])}")
                lean_lines.append(f"def node{idx} : TopKCert := .splitMerge node{li} node{ri} {nd['k']} mw{idx}")
                if ok:
                    lean_lines.append(f"theorem mw{idx}_val : mw{idx}.all (validWire {k1 + k2}) = true := by decide")
                    lean_lines.append("set_option maxRecDepth 4096 in")
                    lean_lines.append(f"theorem mw{idx}_chk : checkMergeTopK01 {k1} {k2} {ok_tot} mw{idx} = true := by decide")
                    lean_lines.append(
                        f"theorem node{idx}_ok : node{idx}.check = true :="
                    )
                    lean_lines.append(
                        f"  sm_ok node{li} node{ri} {nd['k']} mw{idx} (by decide) rfl rfl node{li}_ok node{ri}_ok mw{idx}_val mw{idx}_chk"
                    )
            else:
                li, ri = nd["left"], nd["right"]
                w_tot = widths[li] + widths[ri]
                ok_tot = min(nd["k"], w_tot)
                widths.append(w_tot)
                out_ks.append(ok_tot)
                k1, k2 = out_ks[li], out_ks[ri]
                lean_lines.append(f"def lw{idx} : List Nat := {_nats_lit(nd['left_wires'])}")
                lean_lines.append(f"def rw{idx} : List Nat := {_nats_lit(nd['right_wires'])}")
                lean_lines.append(f"def mw{idx} : List (Nat × Nat) := {_pairs_lit(nd['merge_wires'])}")
                lean_lines.append(
                    f"def node{idx} : TopKCert := .partitionMerge lw{idx} rw{idx} node{li} node{ri} {nd['k']} mw{idx}"
                )
                if ok:
                    lean_lines.append(f"theorem mw{idx}_val : mw{idx}.all (validWire {k1 + k2}) = true := by decide")
                    lean_lines.append("set_option maxRecDepth 8192 in")
                    lean_lines.append(
                        f"theorem mw{idx}_chk : checkPartitionMergeTopK01 (lw{idx}.take {k1}) (rw{idx}.take {k2}) {ok_tot} mw{idx} = true := by decide"
                    )
                    lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true :=")
                    lean_lines.append(
                        f"  pm_ok lw{idx} rw{idx} node{li} node{ri} {nd['k']} mw{idx} "
                        f"(by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) "
                        f"rfl rfl node{li}_ok node{ri}_ok mw{idx}_val mw{idx}_chk"
                    )

        root_idx = len(parsed_nodes) - 1
        lean_lines.append(f"def replayNet : List (Nat × Nat) := {_pairs_lit(wires)}")
        if ok:
            lean_lines.append("set_option maxRecDepth 8192 in")
            lean_lines.append(f"theorem replay_flat_eq : node{root_idx}.flatten = replayNet := by decide")
            lean_lines.append("set_option maxRecDepth 8192 in")
            lean_lines.append(f"theorem replay_len_eq : replayNet.length = {cost} := by decide")
            lean_lines.append(
                f"theorem replay_check : RaceToZero.O02TopK.checkO02Case {spec['lean_spec']} replayNet node{root_idx} {cost} = true := by"
            )
            lean_lines.append("  simp only [RaceToZero.O02TopK.checkO02Case, checkTopKCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]")
            lean_lines.append(f"  exact ⟨⟨⟨⟨⟨rfl, rfl⟩, replay_flat_eq⟩, replay_len_eq⟩, by rw [replay_len_eq]; decide⟩, node{root_idx}_ok⟩")
        else:
            lean_lines.append("set_option maxRecDepth 8192 in")
            lean_lines.append(
                f"theorem replay_check : RaceToZero.O02TopK.checkO02Case {spec['lean_spec']} replayNet node{root_idx} {cost} = false := by decide"
            )
        lean_lines.append("#print axioms replay_check")
        lean_lines.append("#print axioms RaceToZero.O02TopK.checkO02Case_sound")
        lean_lines.append("")
        snippet = "\n".join(lean_lines)
        return canonical, ok, cost, err, snippet, [
            "replay_check",
            "RaceToZero.O02TopK.checkO02Case_sound",
        ]

    raise ValidationError(f"Unsupported race_id: {race_id!r}.")


def _detect_lean_sysroot(lake_bin: str) -> pathlib.Path:
    proc = subprocess.run(
        [lake_bin, "env", "printenv", "LEAN_SYSROOT"],
        cwd=_LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"lake env printenv LEAN_SYSROOT failed: {proc.stderr.strip()}")
    return pathlib.Path(proc.stdout.strip()).resolve()


def _detect_lean_version() -> str:
    lean_bin = shutil.which("lean")
    if not lean_bin:
        candidate = pathlib.Path.home() / ".elan" / "bin" / "lean"
        if candidate.is_file():
            lean_bin = str(candidate)
    if not lean_bin:
        raise RuntimeError("Could not locate 'lean' binary.")
    proc = subprocess.run(
        [lean_bin, "--version"],
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def _finalize_receipt(receipt: dict[str, Any]) -> dict[str, Any]:
    receipt["receipt_sha256"] = _sha256_hex(_canonical_json(receipt))
    return receipt


def _error_receipt(
    race_id: str | None,
    spec_version: int | None,
    canonical_plan_sha256: str | None,
    error: str,
    lean_version: str = "unavailable",
    isolation_receipt: dict[str, Any] | None = None,
    *,
    rejection_category: str | None = "invalid_syntax",
    source_kind: str | None = None,
    canonical_sbean_sha256: str | None = None,
    lowered_ir_sha256: str | None = None,
    case_id: str | None = None,
    parser_mode: str | None = None,
    replay_command: str = "python3 -m checkers.replay --input <candidate.sbean>",
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "receipt_version": RECEIPT_VERSION,
        "race_id": race_id,
        "spec_version": spec_version,
        "canonical_plan_sha256": canonical_plan_sha256,
        "accepted": False,
        "cost": None,
        "theorem": _THEOREM_BY_RACE.get(race_id or "", None),
        "lean_version": lean_version,
        "axioms": [],
        "assumptions": _ASSUMPTIONS_BY_RACE.get(race_id or "", [
            "Submission rejected before Lean invocation."
        ]),
        "replay_command": replay_command,
        "error": error,
        "rejection_category": rejection_category,
        "isolation_receipt": isolation_receipt,
        "signing_note": (
            "Unsigned local receipt digest only; production receipts require "
            "an external operator signing key outside workers."
        ),
    }
    if source_kind is not None:
        body["source_kind"] = source_kind
    if canonical_sbean_sha256 is not None:
        body["canonical_sbean_sha256"] = canonical_sbean_sha256
    if lowered_ir_sha256 is not None:
        body["lowered_ir_sha256"] = lowered_ir_sha256
    if case_id is not None:
        body["case_id"] = case_id
    if parser_mode is not None:
        body["parser_mode"] = parser_mode
    return _finalize_receipt(body)


def verify_payload_bytes(
    raw_bytes: bytes,
    timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    *,
    require_hard_isolation: bool | None = None,
    require_cgroup_limits: bool | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Validate bounded JSON bytes and kernel-replay the plan in Lean 4."""
    from security import sandbox as rtz_sandbox

    if type(timeout_seconds) is not int or timeout_seconds < 1:
        return _error_receipt(
            None, None, None,
            f"timeout_seconds must be a positive integer (got {type(timeout_seconds).__name__}: {timeout_seconds!r}).",
        )

    if isolation_policy is not None:
        if not isinstance(isolation_policy, rtz_sandbox.IsolationPolicy):
            return _error_receipt(
                None, None, None,
                "isolation_policy must be an IsolationPolicy instance or None.",
            )
        eff_policy: rtz_sandbox.IsolationPolicy | None = isolation_policy
        eff_isolation = (
            eff_policy.require_hard_isolation
            or eff_policy.require_network_isolation
            or eff_policy.require_fs_isolation
        )
        eff_cgroup = eff_policy.require_cgroup_limits
    else:
        if require_hard_isolation is not None and type(require_hard_isolation) is not bool:
            return _error_receipt(
                None, None, None,
                f"require_hard_isolation must be a bool or None (got {type(require_hard_isolation).__name__}).",
            )
        if require_cgroup_limits is not None and type(require_cgroup_limits) is not bool:
            return _error_receipt(
                None, None, None,
                f"require_cgroup_limits must be a bool or None (got {type(require_cgroup_limits).__name__}).",
            )
        eff_isolation = (
            rtz_sandbox.is_production_isolation_required()
            if require_hard_isolation is None
            else require_hard_isolation
        )
        eff_cgroup = (
            rtz_sandbox.is_production_isolation_required()
            if require_cgroup_limits is None
            else require_cgroup_limits
        )
        if eff_isolation and eff_cgroup:
            eff_policy = rtz_sandbox.production_isolation_policy(
                wall_timeout_seconds=timeout_seconds,
                cpu_seconds=max(5, timeout_seconds),
            )
        elif eff_isolation or eff_cgroup:
            eff_policy = rtz_sandbox.development_isolation_policy(
                require_hard_isolation=eff_isolation,
                require_network_isolation=eff_isolation,
                require_fs_isolation=eff_isolation,
                require_cgroup_limits=eff_cgroup,
                wall_timeout_seconds=timeout_seconds,
                cpu_seconds=max(5, timeout_seconds),
            )
        else:
            eff_policy = None

    try:
        envelope = parse_bounded_json(raw_bytes)
        _require_exact_keys(
            envelope,
            frozenset({"race_id", "spec_version", "plan"}),
            optional=frozenset({"parent_id"}),
            label="submission",
        )
        race_id = envelope["race_id"]
        if type(race_id) is not str or race_id not in SUPPORTED_RACES:
            raise ValidationError(
                f"Unsupported race_id; allowed: {', '.join(sorted(SUPPORTED_RACES))}."
            )
        spec_version = _require_strict_int(envelope["spec_version"], 1, 1000, "spec_version")
        if "parent_id" in envelope and envelope["parent_id"] is not None:
            pid = envelope["parent_id"]
            if type(pid) is not str or not _PARENT_ID_RE.match(pid):
                raise ValidationError("parent_id must be null or match ^[A-Za-z0-9._:-]{1,64}$.")
        canonical_plan, ok, cost, plan_err, snippet, required_thms = _validate_and_build_snippet(
            race_id, spec_version, envelope["plan"]
        )
    except ValidationError as exc:
        iso_dict = rtz_sandbox.evaluate_isolation_policy(eff_policy).to_dict() if eff_policy is not None else rtz_sandbox.evaluate_isolation_policy(None).to_dict()
        return _error_receipt(None, None, None, str(exc), isolation_receipt=iso_dict)

    plan_digest = _sha256_hex(_canonical_json({
        "race_id": race_id,
        "spec_version": spec_version,
        "plan": canonical_plan,
    }))

    iso_receipt = rtz_sandbox.evaluate_isolation_policy(eff_policy)
    iso_dict = iso_receipt.to_dict()

    if eff_isolation or eff_cgroup:
        if iso_receipt.sandbox_status == "unavailable":
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"sandbox_unavailable: {iso_receipt.reason}",
                isolation_receipt=iso_dict,
            )

    try:
        lake = _CHECK_AXIOMS.find_lake_binary()
        lean_version = _detect_lean_version()
    except (FileNotFoundError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return _error_receipt(
            race_id, spec_version, plan_digest,
            f"Lean toolchain unavailable: {exc}",
            isolation_receipt=iso_dict,
        )

    if EXPECTED_LEAN_VERSION not in lean_version:
        return _error_receipt(
            race_id,
            spec_version,
            plan_digest,
            f"Unexpected Lean version '{lean_version}'; expected {EXPECTED_LEAN_VERSION}.",
            lean_version=lean_version,
            isolation_receipt=iso_dict,
        )

    if eff_isolation or eff_cgroup:
        try:
            lean_sysroot = _detect_lean_sysroot(lake)
        except (RuntimeError, subprocess.TimeoutExpired, OSError) as exc:
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Lean sysroot unavailable: {exc}",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
        lean_lib_dir = (_LEAN_DIR / ".lake" / "build" / "lib").resolve()
        if not lean_lib_dir.is_dir():
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Compiled Lean library dir missing ({lean_lib_dir}); run lake build first.",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
        assert eff_policy is not None
        sb = rtz_sandbox.run_isolated_cpu_command(
            ["/opt/rtz-lean/bin/lean", "/work/Replay.lean"],
            workdir_files={"Replay.lean": snippet},
            isolation_policy=eff_policy,
            trusted_toolchain_binds=(
                (str(lean_sysroot), "/opt/rtz-lean"),
                (str(lean_lib_dir), "/opt/rtz-lean-lib"),
            ),
            extra_env={"LEAN_PATH": "/opt/rtz-lean-lib"},
        )
        iso_dict = sb.isolation_receipt.to_dict() if sb.isolation_receipt is not None else iso_dict
        if sb.status == "unavailable":
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"sandbox_unavailable: {sb.reason}",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
        if sb.status == "rejected":
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"sandbox_rejected: {sb.reason}",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
        if sb.status == "timeout":
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Lean replay timed out after {eff_policy.wall_timeout_seconds}s.",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
        combined = "\n".join(part for part in (sb.stdout, sb.stderr) if part)
        if sb.status != "completed" or sb.returncode != 0:
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Lean replay failed (exit {sb.returncode}): {combined.strip()}",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )
    else:
        try:
            with tempfile.TemporaryDirectory(prefix="rtz_replay_") as tmpdir:
                snippet_path = pathlib.Path(tmpdir) / "Replay.lean"
                snippet_path.write_text(snippet, encoding="utf-8")
                proc = subprocess.run(
                    [lake, "env", "lean", str(snippet_path)],
                    cwd=_LEAN_DIR,
                    capture_output=True,
                    text=True,
                    timeout=timeout_seconds,
                    check=False,
                )
        except subprocess.TimeoutExpired:
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Lean replay timed out after {timeout_seconds}s.",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )

        combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part)
        if proc.returncode != 0:
            return _error_receipt(
                race_id,
                spec_version,
                plan_digest,
                f"Lean replay failed (exit {proc.returncode}): {combined.strip()}",
                lean_version=lean_version,
                isolation_receipt=iso_dict,
            )

    parsed_axioms, axiom_errors = _CHECK_AXIOMS.verify_axioms_output(
        combined, set(required_thms)
    )
    if axiom_errors:
        return _error_receipt(
            race_id,
            spec_version,
            plan_digest,
            "Axiom check failed: " + "; ".join(axiom_errors),
            lean_version=lean_version,
            isolation_receipt=iso_dict,
        )

    all_axioms = sorted({ax for axs in parsed_axioms.values() for ax in axs})
    resolved_theorem = (
        required_thms[1]
        if len(required_thms) >= 2
        else _THEOREM_BY_RACE[race_id]
    )
    return _finalize_receipt({
        "receipt_version": RECEIPT_VERSION,
        "race_id": race_id,
        "spec_version": spec_version,
        "canonical_plan_sha256": plan_digest,
        "accepted": ok,
        "cost": cost if ok else None,
        "theorem": resolved_theorem,
        "lean_version": lean_version,
        "axioms": all_axioms,
        "assumptions": _ASSUMPTIONS_BY_RACE[race_id],
        "replay_command": "python3 -m checkers.replay --input <plan.json>",
        "error": None if ok else (plan_err or "Plan rejected by Lean checker."),
        "rejection_category": None if ok else "mathematically_incorrect",
        "isolation_receipt": iso_dict,
        "signing_note": (
            "Unsigned local receipt digest only; production receipts require "
            "an external operator signing key outside workers."
        ),
    })


_OPEN_RACES_PATH = pathlib.Path(__file__).resolve().parent.parent / "challenges" / "open_races.json"

_ARITH_OP_CONSTR = {
    "add": "add",
    "sub": "sub",
    "neg": "neg",
    "mul": "mul",
    "scale": "scale",
}


def _fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _fmt_nat_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(v) for v in xs) + "]"


def _fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(_fmt_int(v) for v in xs) + "]"


def _fmt_opt_nat_list(xs: list[int | None]) -> str:
    return "[" + ", ".join("none" if v is None else f"some {v}" for v in xs) + "]"


def _fmt_opt_int_list(xs: list[int | None]) -> str:
    return "[" + ", ".join("none" if v is None else f"some {_fmt_int(v)}" for v in xs) + "]"


def _fmt_bool_list(xs: list[bool]) -> str:
    return "[" + ", ".join("true" if v else "false" for v in xs) + "]"


def _fmt_nat_pairs(ps: list[list[int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"


def _fmt_nat_triples(ts: list[list[int]]) -> str:
    return "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in ts) + "]"


def _fmt_nat_matrix(mat: list[list[int]]) -> str:
    return "[" + ", ".join(_fmt_nat_list(r) for r in mat) + "]"


def _fmt_opt_nat_matrix(mat: list[list[int | None]]) -> str:
    return "[" + ", ".join(_fmt_opt_nat_list(r) for r in mat) + "]"


def _fmt_opt_int_matrix(mat: list[list[int | None]]) -> str:
    return "[" + ", ".join(_fmt_opt_int_list(r) for r in mat) + "]"


def _fmt_bool_matrix(mat: list[list[bool]]) -> str:
    return "[" + ", ".join(_fmt_bool_list(r) for r in mat) + "]"


def _fmt_int_matrix(mat: list[list[int]]) -> str:
    return "[" + ", ".join(_fmt_int_list(r) for r in mat) + "]"


def _zigzag(x: int) -> int:
    return 2 * abs(x) if x >= 0 else 2 * abs(x) - 1


def _bit_len(n: int) -> int:
    return 1 if n < 2 else n.bit_length()


def _delta_bit_cost(first: int, deltas: list[int]) -> int:
    return _bit_len(_zigzag(first)) + sum(_bit_len(_zigzag(d)) for d in deltas)


def _wire_net_depth(n: int, wires: list[list[int]]) -> int:
    layers = [0] * n
    for a, b in wires:
        d = max(layers[a], layers[b]) + 1
        layers[a] = d
        layers[b] = d
    return max(layers, default=0)


def _perm_cache_cost(spec: dict[str, Any], order: list[int]) -> tuple[bool, int]:
    n = int(spec["num_rows"])
    cap = int(spec["cache_capacity"])
    ptb = int(spec["perm_table_blocks"])
    rpb = int(spec["restore_rows_per_block"])
    rows = spec["rows"]
    if len(order) != n or any(type(x) is not int or x < 0 or x >= n for x in order) or len(set(order)) != n:
        return False, 0
    cache: list[int] = []
    misses = 0
    for r in order:
        for b in rows[r]:
            if b in cache:
                cache.remove(b)
                cache.insert(0, b)
            else:
                misses += 1
                cache.insert(0, b)
                cache = cache[:cap]
    disp = sum(1 for i, r in enumerate(order) if r != i)
    reord = 0 if disp == 0 else ptb + (0 if rpb == 0 else (disp + rpb - 1) // rpb)
    return True, misses + reord


def _emit_topk_cert_lemmas(
    parsed_nodes: list[dict[str, Any]],
    wires: list[list[int]],
    ok: bool,
) -> list[str]:
    """Emit deduplicated compositional TopKCert Lean definitions and proofs."""
    lean_lines: list[str] = [
        "private theorem sm_ok (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat))",
        "    (hk : k ≤ l.width + r.width) (hk1 : l.outK = min k l.width) (hk2 : r.outK = min k r.width)",
        "    (hl : l.check = true) (hr : r.check = true)",
        "    (hmw : mw.all (validWire (l.outK + r.outK)) = true)",
        "    (hm : checkMergeTopK01 l.outK r.outK (min k (l.width + r.width)) mw = true) :",
        "    (TopKCert.splitMerge l r k mw).check = true := by",
        "  simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]",
        "  exact ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hl⟩, hr⟩, hmw⟩, hm⟩",
        "private theorem pm_ok (lw rw : List Nat) (l r : TopKCert) (k : Nat) (mw : List (Nat × Nat))",
        "    (hk : k ≤ l.width + r.width)",
        "    (hlw : lw.length = l.width) (hrw : rw.length = r.width)",
        "    (hincL : strictlyIncreasingB (l.width + r.width) lw = true)",
        "    (hincR : strictlyIncreasingB (l.width + r.width) rw = true)",
        "    (hpart : mergeSorted lw rw = List.range (l.width + r.width))",
        "    (hincS : strictlyIncreasingB (l.width + r.width) (mergeSorted (lw.take l.outK) (rw.take r.outK)) = true)",
        "    (hpref : (mergeSorted (lw.take l.outK) (rw.take r.outK)).take (min k (l.width + r.width)) = List.range (min k (l.width + r.width)))",
        "    (hk1 : l.outK = min k l.width) (hk2 : r.outK = min k r.width)",
        "    (hl : l.check = true) (hr : r.check = true)",
        "    (hmw : mw.all (validWire (l.outK + r.outK)) = true)",
        "    (hm : checkPartitionMergeTopK01 (lw.take l.outK) (rw.take r.outK) (min k (l.width + r.width)) mw = true) :",
        "    (TopKCert.partitionMerge lw rw l r k mw).check = true := by",
        "  simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]",
        "  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hlw⟩, hrw⟩, hincL⟩, hincR⟩, hpart⟩, hincS⟩, hpref⟩, hk1⟩, hk2⟩, hl⟩, hr⟩, hmw⟩, hm⟩",
    ]
    widths: list[int] = []
    out_ks: list[int] = []
    for idx, nd in enumerate(parsed_nodes):
        if nd["kind"] == "leaf":
            widths.append(nd["width"])
            out_ks.append(min(nd["k"], nd["width"]))
            lean_lines.append(
                f"def node{idx} : TopKCert := .leaf {nd['width']} {nd['k']} {_fmt_nat_pairs(nd['wires'])}"
            )
            if ok:
                if nd["width"] >= 7:
                    lean_lines.append("set_option maxRecDepth 16384 in")
                lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true := by decide")
        elif nd["kind"] == "extract_max":
            widths.append(nd["width"])
            out_ks.append(min(nd["k"], nd["width"]))
            lean_lines.append(f"def node{idx} : TopKCert := .extractMax {nd['width']} {nd['k']}")
            if ok:
                lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true := by decide")
        elif nd["kind"] == "split_merge":
            li, ri = nd["left"], nd["right"]
            w_tot = widths[li] + widths[ri]
            ok_tot = min(nd["k"], w_tot)
            widths.append(w_tot)
            out_ks.append(ok_tot)
            k1, k2 = out_ks[li], out_ks[ri]
            lean_lines.append(f"def mw{idx} : List (Nat × Nat) := {_fmt_nat_pairs(nd['merge_wires'])}")
            lean_lines.append(f"def node{idx} : TopKCert := .splitMerge node{li} node{ri} {nd['k']} mw{idx}")
            if ok:
                lean_lines.append(f"theorem mw{idx}_val : mw{idx}.all (validWire {k1 + k2}) = true := by decide")
                lean_lines.append("set_option maxRecDepth 4096 in")
                lean_lines.append(f"theorem mw{idx}_chk : checkMergeTopK01 {k1} {k2} {ok_tot} mw{idx} = true := by decide")
                lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true :=")
                lean_lines.append(
                    f"  sm_ok node{li} node{ri} {nd['k']} mw{idx} (by decide) rfl rfl node{li}_ok node{ri}_ok mw{idx}_val mw{idx}_chk"
                )
        else:
            li, ri = nd["left"], nd["right"]
            w_tot = widths[li] + widths[ri]
            ok_tot = min(nd["k"], w_tot)
            widths.append(w_tot)
            out_ks.append(ok_tot)
            k1, k2 = out_ks[li], out_ks[ri]
            lean_lines.append(f"def lw{idx} : List Nat := {_fmt_nat_list(nd['left_wires'])}")
            lean_lines.append(f"def rw{idx} : List Nat := {_fmt_nat_list(nd['right_wires'])}")
            lean_lines.append(f"def mw{idx} : List (Nat × Nat) := {_fmt_nat_pairs(nd['merge_wires'])}")
            lean_lines.append(
                f"def node{idx} : TopKCert := .partitionMerge lw{idx} rw{idx} node{li} node{ri} {nd['k']} mw{idx}"
            )
            if ok:
                lean_lines.append(f"theorem mw{idx}_val : mw{idx}.all (validWire {k1 + k2}) = true := by decide")
                lean_lines.append("set_option maxRecDepth 8192 in")
                lean_lines.append(
                    f"theorem mw{idx}_chk : checkPartitionMergeTopK01 (lw{idx}.take {k1}) (rw{idx}.take {k2}) {ok_tot} mw{idx} = true := by decide"
                )
                lean_lines.append(f"theorem node{idx}_ok : node{idx}.check = true :=")
                lean_lines.append(
                    f"  pm_ok lw{idx} rw{idx} node{li} node{ri} {nd['k']} mw{idx} "
                    f"(by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) "
                    f"rfl rfl node{li}_ok node{ri}_ok mw{idx}_val mw{idx}_chk"
                )
    return lean_lines


def _load_open_race_registry(open_races_path: pathlib.Path | None = None) -> dict[str, dict[str, Any]]:
    target = _OPEN_RACES_PATH if open_races_path is None else pathlib.Path(open_races_path)
    if not target.is_file():
        return {}
    doc = json.loads(target.read_text(encoding="utf-8"))
    if not isinstance(doc, dict) or doc.get("schema_version") != "rtz-open-races-v1":
        raise ValidationError(f"Invalid open_races registry at {target}")
    out: dict[str, dict[str, Any]] = {}
    for entry in doc.get("races", []):
        if not isinstance(entry, dict):
            continue
        if entry.get("activation_status") == "open":
            out[str(entry["race_id"])] = entry
        elif (
            open_races_path is not None
            and entry.get("activation_status") == "research_backlog_draft"
            and entry.get("internal_only") is True
            and entry.get("source") == "xlr8_internal_pilot"
        ):
            out[str(entry["race_id"])] = entry
    return out


def _eval_mask_cell(spec: dict[str, Any], r: int, c: int) -> bool:
    mode = str(spec.get("mask_mode", "causal"))
    if mode == "causal":
        return c <= r
    if mode == "full":
        return True
    if mode == "lower_band":
        bw = int(spec["band_width"])
        return c <= r and (r - c) < bw
    if mode == "explicit":
        mat = spec["mask"]
        return bool(mat[r][c])
    raise ValidationError(f"Unsupported mask_mode: {mode!r}")


def _build_open_race_snippet(
    entry: dict[str, Any],
    plan: dict[str, Any],
) -> tuple[bool, int, str | None, str, list[str], str]:
    """Build a data-only Lean 4.14.0 verification snippet for any open race in `open_races.json`.

    Returns `(expected_ok, derived_cost, error_msg, lean_snippet, required_thms, master_theorem)`.
    Note: `expected_ok` is strictly cross-checked by Lean `:= by decide`; if Python
    and Lean ever disagree, `lake env lean` exits non-zero and fails closed!
    """
    rid = str(entry["race_id"])
    family = str(entry["checker_family"])
    alg_block = str(entry["alg_block"])
    submode = entry.get("alg_submode")
    case_id = str(plan.get("case_id", ""))
    case_entry = next(
        (c for c in entry.get("cases", []) if isinstance(c, dict) and c.get("case_id") == case_id),
        None,
    )
    if case_entry is None:
        raise ValidationError(f"Unknown case_id {case_id!r} for open race {rid}.")
    spec = case_entry.get("spec_data")
    if not isinstance(spec, dict):
        raise ValidationError(f"Missing spec_data for ({rid}, {case_id}) in open_races.json.")

    if family == "PermutationCache" and alg_block == "perm_schedule":
        order = [_require_strict_int(v, 0, 4096, f"order[{i}]") for i, v in enumerate(plan["order"])]
        ok, cost = _perm_cache_cost(spec, order)
        rows = [[int(x) for x in row] for row in spec["rows"]]
        cap = int(spec["cache_capacity"])
        ptb = int(spec["perm_table_blocks"])
        rpb = int(spec["restore_rows_per_block"])
        rows_lit = _fmt_nat_matrix(rows)
        ord_lit = _fmt_nat_list(order)
        thm = "RaceToZero.Families.PermutationCache.checkPermCache_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.PermutationCache",
            "open RaceToZero.Families.PermutationCache",
            f"def replayRows : List (List Nat) := {rows_lit}",
            f"def replayPlan : List Nat := {ord_lit}",
            "set_option maxRecDepth 16384 in",
            f"theorem replay_check : checkPermCache {cap} {ptb} {rpb} replayRows replayPlan {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else "Rejected by PermutationCache checker."), snippet, ["replay_check", thm], thm

    if family == "ArithmeticCircuit" and alg_block == "dag":
        n_in = _require_strict_int(spec["num_inputs"], 1, 1024, "spec.num_inputs")
        max_ops = _require_strict_int(spec["max_ops"], 0, 4096, "spec.max_ops")
        raw_ops = plan["ops"]
        out = [_require_strict_int(v, 0, 8192, f"out[{i}]") for i, v in enumerate(plan["out"])]
        is_linear = (submode == "linear") or ("matrix_W" in spec and "target_polys" not in spec)
        if is_linear:
            max_l1 = _require_strict_int(spec["max_l1"], 0, 10**6, "spec.max_l1")
            W = [[int(x) for x in r] for r in spec["matrix_W"]]
            ops_l: list[tuple[str, int, int]] = []
            for i, op in enumerate(raw_ops):
                if len(op) != 3 or op[0] not in ("add", "sub"):
                    raise ValidationError(f"Linear DAG op[{i}] must be ['add'|'sub', lhs, rhs].")
                ops_l.append((op[0], _require_strict_int(op[1], 0, 8192, "lhs"), _require_strict_int(op[2], 0, 8192, "rhs")))
            # Pure-Python symbolic eval
            regs: list[list[int]] = [[1 if j == i else 0 for j in range(n_in)] for i in range(n_in)]
            acyclic_l = True
            for idx, (k, l, r) in enumerate(ops_l):
                if l >= n_in + idx or r >= n_in + idx:
                    acyclic_l = False
                    break
                row = [regs[l][j] + regs[r][j] if k == "add" else regs[l][j] - regs[r][j] for j in range(n_in)]
                regs.append(row)
            meta_l_ok = len(ops_l) <= max_ops and len(out) == len(W) and acyclic_l
            bounds_l_ok = meta_l_ok and all(len(row) == n_in and sum(abs(v) for v in row) <= max_l1 for row in regs)
            out_l_ok = meta_l_ok and all(out[i] < len(regs) and regs[out[i]] == W[i] for i in range(len(W)))
            ok = meta_l_ok and bounds_l_ok and out_l_ok
            cost = len(ops_l)
            w_lit = _fmt_int_matrix(W)
            out_lit = _fmt_nat_list(out)
            if len(ops_l) > 64:
                thm = "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound"
                lean_ops_l = [f"Op.mk OpKind.{k} {l} {r}" for k, l, r in ops_l]
                chunk_size = 16
                op_chunks_l = [lean_ops_l[i : i + chunk_size] for i in range(0, len(lean_ops_l), chunk_size)]
                lines_l: list[str] = [
                    "import RaceToZero.Families.ArithmeticCircuit",
                    "open RaceToZero.Families.ArithmeticCircuit",
                    f"def replayW : List (List Int) := {w_lit}",
                ]
                for ci, ch in enumerate(op_chunks_l):
                    lines_l.append(f"private def ops_{ci} : List Op := [{', '.join(ch)}]")
                ops_expr_l = f"ops_{len(op_chunks_l) - 1}"
                for ci in range(len(op_chunks_l) - 2, -1, -1):
                    ops_expr_l = f"(ops_{ci} ++ {ops_expr_l})"
                lines_l.append(f"def replayDag : LinearDAG := {{ ops := {ops_expr_l}, out := {out_lit} }}")
                meta_l_expr = (
                    f"((replayDag.ops.length <= {max_ops}) && "
                    f"(replayDag.ops.length == {cost}) && "
                    f"(replayDag.out.length == replayW.length) && "
                    f"opsAcyclic {n_in} replayDag.ops && "
                    f"(replayWitness.length == {n_in} + replayDag.ops.length))"
                )
                if ok:
                    for wi, row in enumerate(regs):
                        lines_l.append(f"private def r{wi} : List Int := {_fmt_int_list(row)}")
                    rnames = ", ".join(f"r{wi}" for wi in range(len(regs)))
                    lines_l.append(f"def replayWitness : List (List Int) := [{rnames}]")
                    lines_l.append("set_option maxRecDepth 16384 in")
                    lines_l.append(f"private theorem replay_meta : {meta_l_expr} = true := by decide")
                    lines_l.append("set_option maxRecDepth 16384 in")
                    lines_l.append(f"private theorem replay_init : (replayWitness.take {n_in} == initBasis {n_in}) = true := by decide")
                    off = n_in
                    for ci, ch in enumerate(op_chunks_l):
                        lines_l.append("set_option maxHeartbeats 8000000 in")
                        lines_l.append("set_option maxRecDepth 16384 in")
                        lines_l.append(f"private theorem chunk_{ci} : checkLinearWitnessOps replayWitness {off} ops_{ci} = true := by decide")
                        off += len(ch)
                    wit_t = f"chunk_{len(op_chunks_l) - 1}"
                    for ci in range(len(op_chunks_l) - 2, -1, -1):
                        wit_t = f"(checkLinearWitnessOps_append _ _ ops_{ci} _ chunk_{ci} {wit_t})"
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(f"private theorem replay_wit : checkLinearWitnessOps replayWitness {n_in} replayDag.ops = true := {wit_t}")
                    lines_l.append("set_option maxHeartbeats 8000000 in")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"private theorem replay_bounds : replayWitness.all (fun r => r.length == {n_in} && Nat.ble (rowL1 r) {max_l1}) = true := by decide"
                    )
                    lines_l.append("set_option maxHeartbeats 8000000 in")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        "private theorem replay_out : (replayDag.out.zip replayW).all "
                        "(fun pair => match replayWitness[pair.1]? with | some r => r == pair.2 | none => false) = true := by decide"
                    )
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"theorem replay_check : checkLinearDAGWitness {n_in} {max_ops} {max_l1} replayW replayDag replayWitness {cost} = true :="
                    )
                    lines_l.append("  checkLinearDAGWitness_intro _ _ _ _ _ _ _ replay_meta replay_init replay_wit replay_bounds replay_out")
                elif not meta_l_ok:
                    lines_l.append("def replayWitness : List (List Int) := []")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(f"private theorem replay_meta_false : {meta_l_expr} = false := by decide")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"theorem replay_check : checkLinearDAGWitness {n_in} {max_ops} {max_l1} replayW replayDag replayWitness {cost} = false :="
                    )
                    lines_l.append("  checkLinearDAGWitness_false_of_meta_false _ _ _ _ _ _ _ replay_meta_false")
                elif not bounds_l_ok:
                    for wi, row in enumerate(regs):
                        lines_l.append(f"private def r{wi} : List Int := {_fmt_int_list(row)}")
                    rnames = ", ".join(f"r{wi}" for wi in range(len(regs)))
                    lines_l.append(f"def replayWitness : List (List Int) := [{rnames}]")
                    lines_l.append("set_option maxHeartbeats 8000000 in")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"private theorem replay_bounds_false : replayWitness.all (fun r => r.length == {n_in} && Nat.ble (rowL1 r) {max_l1}) = false := by decide"
                    )
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"theorem replay_check : checkLinearDAGWitness {n_in} {max_ops} {max_l1} replayW replayDag replayWitness {cost} = false :="
                    )
                    lines_l.append("  checkLinearDAGWitness_false_of_bounds_false _ _ _ _ _ _ _ replay_bounds_false")
                else:
                    for wi, row in enumerate(regs):
                        lines_l.append(f"private def r{wi} : List Int := {_fmt_int_list(row)}")
                    rnames = ", ".join(f"r{wi}" for wi in range(len(regs)))
                    lines_l.append(f"def replayWitness : List (List Int) := [{rnames}]")
                    lines_l.append("set_option maxHeartbeats 8000000 in")
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        "private theorem replay_out_false : (replayDag.out.zip replayW).all "
                        "(fun pair => match replayWitness[pair.1]? with | some r => r == pair.2 | none => false) = false := by decide"
                    )
                    lines_l.append("set_option maxRecDepth 32768 in")
                    lines_l.append(
                        f"theorem replay_check : checkLinearDAGWitness {n_in} {max_ops} {max_l1} replayW replayDag replayWitness {cost} = false :="
                    )
                    lines_l.append("  checkLinearDAGWitness_false_of_out_false _ _ _ _ _ _ _ replay_out_false")
                lines_l.extend(["#print axioms replay_check", f"#print axioms {thm}", ""])
                return ok, cost, (None if ok else "Rejected by ArithmeticCircuit linear DAG witness checker."), "\n".join(lines_l), ["replay_check", thm], thm

            ops_lit = "[" + ", ".join(f"Op.mk OpKind.{k} {l} {r}" for k, l, r in ops_l) + "]"
            thm = "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ArithmeticCircuit",
                "open RaceToZero.Families.ArithmeticCircuit",
                "set_option maxHeartbeats 8000000",
                "set_option maxRecDepth 16384",
                f"def replayW : List (List Int) := {w_lit}",
                f"def replayDag : LinearDAG := {{ ops := {ops_lit}, out := {out_lit} }}",
                f"theorem replay_check : checkLinearDAG {n_in} {max_ops} {max_l1} replayW replayDag {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by ArithmeticCircuit linear DAG checker."), snippet, ["replay_check", thm], thm

        max_muls = _require_strict_int(spec["max_muls"], 0, 4096, "spec.max_muls")
        max_add_subs = _require_strict_int(spec["max_add_subs"], 0, 4096, "spec.max_add_subs")
        max_coeff_abs = _require_strict_int(spec["max_coeff_abs"], 0, 10**9, "spec.max_coeff_abs")
        target_polys: list[list[tuple[list[int], int]]] = [
            [(sorted(int(vi) for vi in mon), int(coeff)) for mon, coeff in poly]
            for poly in spec["target_polys"]
        ]
        # Canonical sparse polynomial helpers mirroring ArithmeticCircuit.lean
        def _poly_add_term(p: dict[tuple[int, ...], int], m: tuple[int, ...], c: int) -> None:
            nc = p.get(m, 0) + c
            if nc == 0:
                p.pop(m, None)
            else:
                p[m] = nc

        def _poly_norm(terms: list[tuple[list[int], int]]) -> dict[tuple[int, ...], int]:
            p: dict[tuple[int, ...], int] = {}
            for m, c in terms:
                _poly_add_term(p, tuple(sorted(m)), c)
            return p

        p_regs: list[dict[tuple[int, ...], int]] = [{(i,): 1} for i in range(n_in)]
        n_muls = 0
        n_add_subs = 0
        lean_ops: list[str] = []
        parsed_ops: list[tuple[str, int, int]] = []
        acyclic_ok = True
        scales_ok = True
        for idx, op in enumerate(raw_ops):
            op_k = op[0]
            if op_k not in _ARITH_OP_CONSTR:
                raise ValidationError(f"Unsupported ArithOp {op_k!r}")
            cur_reg = n_in + idx
            if op_k == "neg":
                s = _require_strict_int(op[1], 0, 8192, "src")
                lean_ops.append(f"ArithOp.neg {s}")
                parsed_ops.append(("neg", s, 0))
                n_add_subs += 1
                if s < cur_reg and acyclic_ok:
                    p_regs.append({m: -c for m, c in p_regs[s].items()})
                else:
                    acyclic_ok = False
            elif op_k == "scale":
                c_val = _require_strict_int(op[1], -10**9, 10**9, "coeff")
                s = _require_strict_int(op[2], 0, 8192, "src")
                lean_ops.append(f"ArithOp.scale {_fmt_int(c_val)} {s}")
                parsed_ops.append(("scale", c_val, s))
                if abs(c_val) > max_coeff_abs:
                    scales_ok = False
                if s < cur_reg and acyclic_ok:
                    p_regs.append({} if c_val == 0 else {m: c_val * c for m, c in p_regs[s].items()})
                else:
                    acyclic_ok = False
            else:
                l = _require_strict_int(op[1], 0, 8192, "lhs")
                r = _require_strict_int(op[2], 0, 8192, "rhs")
                lean_ops.append(f"ArithOp.{op_k} {l} {r}")
                parsed_ops.append((op_k, l, r))
                if op_k == "mul":
                    n_muls += 1
                else:
                    n_add_subs += 1
                if l < cur_reg and r < cur_reg and acyclic_ok:
                    if op_k == "add":
                        np = dict(p_regs[l])
                        for m, c in p_regs[r].items():
                            _poly_add_term(np, m, c)
                        p_regs.append(np)
                    elif op_k == "sub":
                        np = dict(p_regs[l])
                        for m, c in p_regs[r].items():
                            _poly_add_term(np, m, -c)
                        p_regs.append(np)
                    else:  # mul
                        np = {}
                        for m1, c1 in p_regs[l].items():
                            for m2, c2 in p_regs[r].items():
                                _poly_add_term(np, tuple(sorted(m1 + m2)), c1 * c2)
                        p_regs.append(np)
                else:
                    acyclic_ok = False
        meta_ok = (
            len(raw_ops) <= max_ops
            and n_muls <= max_muls
            and n_add_subs <= max_add_subs
            and len(out) == len(target_polys)
            and acyclic_ok
            and scales_ok
        )
        wit_polys: list[list[tuple[list[int], int]]] = []
        bad_out_idx: int | None = None
        if meta_ok and len(p_regs) == n_in + len(raw_ops):
            wit_polys = [
                [(list(m), c) for m, c in sorted(pr.items(), key=lambda kv: kv[0])]
                for pr in p_regs
            ]
            for oi in range(len(target_polys)):
                if out[oi] >= len(wit_polys) or wit_polys[out[oi]] != target_polys[oi]:
                    bad_out_idx = oi
                    break
        ok = meta_ok and (len(wit_polys) == n_in + len(raw_ops)) and (bad_out_idx is None)
        cost_metric = str(spec.get("cost_metric", "ops"))
        if cost_metric == "muls":
            cost = n_muls
        elif cost_metric == "muls_plus_add_subs":
            cost = n_muls + n_add_subs
        else:
            cost = len(raw_ops)
        def _fmt_poly(poly: list[tuple[list[int], int]]) -> str:
            return "[" + ", ".join(f"({_fmt_nat_list(m)}, {_fmt_int(c)})" for m, c in poly) + "]"
        ops_lit = "[" + ", ".join(lean_ops) + "]"
        out_lit = _fmt_nat_list(out)
        thm = "RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound"
        meta_expr = (
            f"((replayDag.ops.length <= {max_ops}) && "
            f"(arithMulCount replayDag.ops <= {max_muls}) && "
            f"(arithMulCount replayDag.ops == {n_muls}) && "
            f"(arithAddSubCount replayDag.ops <= {max_add_subs}) && "
            f"(arithAddSubCount replayDag.ops == {n_add_subs}) && "
            f"(replayDag.out.length == replayPolys.length) && "
            f"arithOpsAcyclic {n_in} replayDag.ops && "
            f"arithScalesBounded {max_coeff_abs} replayDag.ops && "
            f"(replayWitness.length == {n_in} + replayDag.ops.length))"
        )
        # Emit explicit-constructor chunked witness proofs (16 ops/chunk) so Lean 4.14.0
        # avoids postponed dot-notation elaborator blowup and frees kernel whnf caches per chunk.
        lines: list[str] = [
            "import RaceToZero.Families.ArithmeticCircuit",
            "open RaceToZero.Families.ArithmeticCircuit",
        ]
        for ti, tp in enumerate(target_polys):
            lines.append(f"private def t{ti} : Poly := {_fmt_poly(tp)}")
        t_names = ", ".join(f"t{ti}" for ti in range(len(target_polys)))
        lines.append(f"def replayPolys : List Poly := [{t_names}]")
        chunk_size = 16
        op_chunks = [lean_ops[i : i + chunk_size] for i in range(0, len(lean_ops), chunk_size)]
        if not op_chunks:
            lines.append(f"def replayDag : ArithDAG := {{ ops := [], out := {out_lit} }}")
        else:
            for ci, chunk in enumerate(op_chunks):
                lines.append(f"private def ops_{ci} : List ArithOp := [{', '.join(chunk)}]")
            # Right-associate append to match nested `checkArithWitnessOps_append`
            ops_expr = f"ops_{len(op_chunks) - 1}"
            for ci in range(len(op_chunks) - 2, -1, -1):
                ops_expr = f"(ops_{ci} ++ {ops_expr})"
            lines.append(f"def replayDag : ArithDAG := {{ ops := {ops_expr}, out := {out_lit} }}")
        if ok:
            for wi, wp in enumerate(wit_polys):
                lines.append(f"private def w{wi} : Poly := {_fmt_poly(wp)}")
            w_names = ", ".join(f"w{wi}" for wi in range(len(wit_polys)))
            lines.append(f"def replayWitness : List Poly := [{w_names}]")
            lines.append("set_option maxRecDepth 16384 in")
            lines.append(f"private theorem replay_meta : {meta_expr} = true := by decide")
            lines.append("set_option maxRecDepth 16384 in")
            lines.append(
                f"private theorem replay_init : (replayWitness.take {n_in} == initPolyBasis {n_in}) = true := by decide"
            )
            if not op_chunks:
                lines.append(
                    f"private theorem replay_wit : checkArithWitnessOps replayWitness {n_in} replayDag.ops = true := "
                    "checkArithWitnessOps_nil _ _"
                )
            else:
                offset = n_in
                for ci, chunk in enumerate(op_chunks):
                    lines.append("set_option maxHeartbeats 8000000 in")
                    lines.append("set_option maxRecDepth 16384 in")
                    lines.append(
                        f"private theorem chunk_{ci} : checkArithWitnessOps replayWitness {offset} ops_{ci} = true := by decide"
                    )
                    offset += len(chunk)
                wit_term = f"chunk_{len(op_chunks) - 1}"
                for ci in range(len(op_chunks) - 2, -1, -1):
                    wit_term = f"(checkArithWitnessOps_append _ _ ops_{ci} _ chunk_{ci} {wit_term})"
                lines.append("set_option maxRecDepth 32768 in")
                lines.append(
                    f"private theorem replay_wit : checkArithWitnessOps replayWitness {n_in} replayDag.ops = true := {wit_term}"
                )
            lines.append("set_option maxHeartbeats 8000000 in")
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                "private theorem replay_out : (replayDag.out.zip replayPolys).all "
                "(fun pair => match replayWitness[pair.1]? with | some sp => sp == pair.2 | none => false) = true := by decide"
            )
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                f"theorem replay_check : checkArithDAGWitness {n_in} {max_ops} {max_muls} {max_add_subs} "
                f"{max_coeff_abs} replayPolys replayDag replayWitness {n_muls} {n_add_subs} = true :="
            )
            lines.append("  checkArithDAGWitness_intro _ _ _ _ _ _ _ _ _ _ replay_meta replay_init replay_wit replay_out")
        elif not meta_ok:
            lines.append("def replayWitness : List Poly := []")
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(f"private theorem replay_meta_false : {meta_expr} = false := by decide")
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                f"theorem replay_check : checkArithDAGWitness {n_in} {max_ops} {max_muls} {max_add_subs} "
                f"{max_coeff_abs} replayPolys replayDag replayWitness {n_muls} {n_add_subs} = false :="
            )
            lines.append("  checkArithDAGWitness_false_of_meta_false _ _ _ _ _ _ _ _ _ _ replay_meta_false")
        else:
            assert bad_out_idx is not None
            for wi, wp in enumerate(wit_polys):
                lines.append(f"private def w{wi} : Poly := {_fmt_poly(wp)}")
            w_names = ", ".join(f"w{wi}" for wi in range(len(wit_polys)))
            lines.append(f"def replayWitness : List Poly := [{w_names}]")
            bad_reg = out[bad_out_idx]
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                f"private theorem bad_out_fail : (match replayWitness[{bad_reg}]? with "
                f"| some sp => sp == t{bad_out_idx} | none => false) = false := by decide"
            )
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                "private theorem replay_out_false : (replayDag.out.zip replayPolys).all "
                "(fun pair => match replayWitness[pair.1]? with | some sp => sp == pair.2 | none => false) = false := by"
            )
            for _ in range(bad_out_idx):
                lines.append("  refine checkArithOutputs_false_tail _ _ _ _ _ ?_")
            lines.append("  exact checkArithOutputs_false_here _ _ _ _ _ bad_out_fail")
            lines.append("set_option maxRecDepth 32768 in")
            lines.append(
                f"theorem replay_check : checkArithDAGWitness {n_in} {max_ops} {max_muls} {max_add_subs} "
                f"{max_coeff_abs} replayPolys replayDag replayWitness {n_muls} {n_add_subs} = false :="
            )
            lines.append("  checkArithDAGWitness_false_of_out_false _ _ _ _ _ _ _ _ _ _ replay_out_false")
        lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(lines)
        return ok, cost, (None if ok else "Rejected by ArithmeticCircuit checkArithDAGWitness."), snippet, ["replay_check", thm], thm

    if family == "ComparatorNetwork" and alg_block == "network":
        import itertools
        wires = [[_require_strict_int(p[0], 0, 255, "i"), _require_strict_int(p[1], 0, 255, "j")] for p in plan["wires"]]
        max_comps = _require_strict_int(spec["max_comparators"], 0, 4096, "spec.max_comparators")
        cert_nodes = plan.get("cert_nodes") or []
        sm = str(submode or "sort")

        def _run_bool(bs: list[int]) -> list[int]:
            cur = list(bs)
            for a, b in wires:
                if cur[a] == 0 and cur[b] == 1:
                    cur[a], cur[b] = 1, 0
            return cur

        if sm == "median":
            w_n = _require_strict_int(spec["width"], 1, 16, "spec.width")
            mid = _require_strict_int(spec["mid"], 0, w_n - 1, "spec.mid")
            ok = len(wires) <= max_comps and all(0 <= a < b < w_n for a, b in wires)
            if ok:
                for bits in itertools.product((0, 1), repeat=w_n):
                    out_b = _run_bool(list(bits))
                    if bool(out_b[mid]) != (sum(bits) > mid):
                        ok = False
                        break
            cost = len(wires)
            thm = "RaceToZero.Families.ComparatorNetwork.checkMedian01_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ComparatorNetwork",
                "open RaceToZero.Families.ComparatorNetwork",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 32768",
                f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                f"theorem replay_check : checkMedian01 {w_n} {mid} {max_comps} replayNet {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkMedian01."), snippet, ["replay_check", thm], thm

        if sm == "merge_depth":
            n1 = _require_strict_int(spec["n1"], 0, 64, "spec.n1")
            n2 = _require_strict_int(spec["n2"], 0, 64, "spec.n2")
            max_depth = _require_strict_int(spec["max_depth"], 0, 1024, "spec.max_depth")
            w_n = n1 + n2
            depth = _wire_net_depth(w_n, wires) if all(0 <= a < b < w_n for a, b in wires) else 0
            ok = len(wires) <= max_comps and depth <= max_depth and all(0 <= a < b < w_n for a, b in wires)
            if ok:
                for c1 in range(n1 + 1):
                    for c2 in range(n2 + 1):
                        bs = [1] * c1 + [0] * (n1 - c1) + [1] * c2 + [0] * (n2 - c2)
                        if _run_bool(bs) != [1] * (c1 + c2) + [0] * (w_n - c1 - c2):
                            ok = False
                            break
                    if not ok:
                        break
            cost_metric = str(spec.get("cost_metric", "comps"))
            cost = depth if cost_metric == "depth" else len(wires)
            thm = "RaceToZero.Families.ComparatorNetwork.checkMergeSortedRunsDepth_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ComparatorNetwork",
                "open RaceToZero.Families.ComparatorNetwork",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 32768",
                f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                f"theorem replay_check : checkMergeSortedRunsDepth {n1} {n2} {max_comps} {max_depth} replayNet {len(wires)} {depth} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkMergeSortedRunsDepth."), snippet, ["replay_check", thm], thm

        if sm == "sort":
            w_n = _require_strict_int(spec["width"], 1, 64, "spec.width")
            cost = len(wires)
            if cert_nodes:
                # Re-use compositional certificate lemmas
                ok = len(wires) <= max_comps and all(0 <= a < b < w_n for a, b in wires)
                if ok:
                    from checkers.families.comparator_network import ComparatorCase, ComparatorNetworkChecker
                    nested_nodes: list[dict[str, Any]] = []
                    for rn in cert_nodes:
                        if rn["kind"] in ("leaf", "extract_max"):
                            nested_nodes.append(dict(rn))
                        else:
                            nn = dict(rn)
                            nn["left"] = nested_nodes[rn["left"]]
                            nn["right"] = nested_nodes[rn["right"]]
                            nested_nodes.append(nn)
                    res = ComparatorNetworkChecker().verify_case(
                        ComparatorCase(race_id=rid, case_id=case_id, width=w_n, top_k=w_n, max_comparators=max_comps, mode="topk"),
                        {"wires": wires, "certificate": nested_nodes[-1]},
                    )
                    ok = res.valid
                thm = "RaceToZero.Families.ComparatorNetwork.checkSort01Cert_sound"
                root_idx = len(cert_nodes) - 1
                lines = [
                    "import RaceToZero.Families.ComparatorNetwork",
                    "open RaceToZero.Families.ComparatorNetwork",
                ]
                lines.extend(_emit_topk_cert_lemmas(cert_nodes, wires, ok))
                lines.append(f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}")
                if ok:
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_flat_eq : node{root_idx}.flatten = replayNet := by decide")
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_len_eq : replayNet.length = {cost} := by decide")
                    lines.append(f"theorem replay_check : checkSort01Cert {w_n} {max_comps} replayNet node{root_idx} {cost} = true := by")
                    lines.append("  simp only [checkSort01Cert, checkTopKCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]")
                    lines.append(f"  exact ⟨⟨⟨⟨⟨rfl, rfl⟩, replay_flat_eq⟩, replay_len_eq⟩, by rw [replay_len_eq]; decide⟩, node{root_idx}_ok⟩")
                else:
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_check : checkSort01Cert {w_n} {max_comps} replayNet node{root_idx} {cost} = false := by decide")
                lines.extend(["#print axioms replay_check", f"#print axioms {thm}", ""])
                return ok, cost, (None if ok else "Rejected by checkSort01Cert."), "\n".join(lines), ["replay_check", thm], thm
            ok = len(wires) <= max_comps and all(0 <= a < b < w_n for a, b in wires)
            if ok:
                for bits in itertools.product((0, 1), repeat=w_n):
                    cnt = sum(bits)
                    if _run_bool(list(bits)) != [1] * cnt + [0] * (w_n - cnt):
                        ok = False
                        break
            if w_n > 8:
                # Compressed Binary Decision Trie (`checkStableSortNet` / `checkSortBT`)
                # verifies N=12..16 sorting networks over all 2^N inputs in < 1.6s pure kernel `decide`.
                thm = "RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound"
                exp_b = "true" if ok else "false"
                snippet = "\n".join([
                    "import RaceToZero.Families.ComparatorNetwork",
                    "open RaceToZero.Families.ComparatorNetwork",
                    "set_option maxHeartbeats 16000000",
                    "set_option maxRecDepth 32768",
                    f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                    f"theorem replay_check : checkStableSortNet {w_n} {max_comps} replayNet {cost} = {exp_b} := by decide",
                    "#print axioms replay_check",
                    f"#print axioms {thm}",
                    "",
                ])
                return ok, cost, (None if ok else "Rejected by checkStableSortNet (BT)."), snippet, ["replay_check", thm], thm
            thm = "RaceToZero.Families.ComparatorNetwork.checkSort01_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ComparatorNetwork",
                "open RaceToZero.Families.ComparatorNetwork",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 32768",
                f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                f"theorem replay_check : checkSort01 {w_n} {max_comps} replayNet {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkSort01."), snippet, ["replay_check", thm], thm

        if sm == "stable_sort":
            w_n = _require_strict_int(spec["width"], 1, 64, "spec.width")
            cost = len(wires)
            ok = len(wires) <= max_comps and all(0 <= a < b < w_n for a, b in wires)
            if ok:
                for bits in itertools.product((0, 1), repeat=w_n):
                    cnt = sum(bits)
                    if _run_bool(list(bits)) != [1] * cnt + [0] * (w_n - cnt):
                        ok = False
                        break
            thm = "RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ComparatorNetwork",
                "open RaceToZero.Families.ComparatorNetwork",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 32768",
                f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                f"theorem replay_check : checkStableSortNet {w_n} {max_comps} replayNet {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkStableSortNet."), snippet, ["replay_check", thm], thm

        if sm == "topk":
            w_n = _require_strict_int(spec["width"], 1, 64, "spec.width")
            w_k = _require_strict_int(spec["top_k"], 1, w_n, "spec.top_k")
            cost = len(wires)
            if cert_nodes:
                from checkers.families.comparator_network import ComparatorCase, ComparatorNetworkChecker
                nested_nodes = []
                for rn in cert_nodes:
                    if rn["kind"] in ("leaf", "extract_max"):
                        nested_nodes.append(dict(rn))
                    else:
                        nn = dict(rn)
                        nn["left"] = nested_nodes[rn["left"]]
                        nn["right"] = nested_nodes[rn["right"]]
                        nested_nodes.append(nn)
                res = ComparatorNetworkChecker().verify_case(
                    ComparatorCase(race_id=rid, case_id=case_id, width=w_n, top_k=w_k, max_comparators=max_comps, mode="topk"),
                    {"wires": wires, "certificate": nested_nodes[-1]},
                )
                ok = res.valid
                thm = "RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound"
                root_idx = len(cert_nodes) - 1
                lines = [
                    "import RaceToZero.Families.ComparatorNetwork",
                    "open RaceToZero.Families.ComparatorNetwork",
                ]
                lines.extend(_emit_topk_cert_lemmas(cert_nodes, wires, ok))
                lines.append(f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}")
                if ok:
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_flat_eq : node{root_idx}.flatten = replayNet := by decide")
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_len_eq : replayNet.length = {cost} := by decide")
                    lines.append(f"theorem replay_check : checkTopKCert {w_n} {w_k} {max_comps} replayNet node{root_idx} {cost} = true := by")
                    lines.append("  simp only [checkTopKCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]")
                    lines.append(f"  exact ⟨⟨⟨⟨⟨rfl, rfl⟩, replay_flat_eq⟩, replay_len_eq⟩, by rw [replay_len_eq]; decide⟩, node{root_idx}_ok⟩")
                else:
                    lines.append("set_option maxRecDepth 8192 in")
                    lines.append(f"theorem replay_check : checkTopKCert {w_n} {w_k} {max_comps} replayNet node{root_idx} {cost} = false := by decide")
                lines.extend(["#print axioms replay_check", f"#print axioms {thm}", ""])
                return ok, cost, (None if ok else "Rejected by checkTopKCert."), "\n".join(lines), ["replay_check", thm], thm
            ok = len(wires) <= max_comps and all(0 <= a < b < w_n for a, b in wires)
            if ok:
                for weight in range(w_k + 1):
                    for ones_pos in itertools.combinations(range(w_n), weight):
                        bs = [0] * w_n
                        for p in ones_pos:
                            bs[p] = 1
                        if _run_bool(bs)[:w_k] != [1] * weight + [0] * (w_k - weight):
                            ok = False
                            break
                    if not ok:
                        break
            thm = "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ComparatorNetwork",
                "open RaceToZero.Families.ComparatorNetwork",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 65536",
                f"def replayNet : List (Nat × Nat) := {_fmt_nat_pairs(wires)}",
                f"theorem replay_check : checkTopKHammingLeK {w_n} {w_k} {max_comps} replayNet {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkTopKHammingLeK."), snippet, ["replay_check", thm], thm

    if family == "ExactTilingSchedule":
        if alg_block == "tiles":
            rows_n = _require_strict_int(spec["rows"], 1, 65536, "spec.rows")
            cols_n = _require_strict_int(spec["cols"], 1, 65536, "spec.cols")
            max_tiles = _require_strict_int(spec["max_tiles"], 0, 4096, "spec.max_tiles")
            tiles = [[_require_strict_int(v, 0, 65536, "tile") for v in t] for t in plan["tiles"]]
            cost = sum((r1 - r0) * (c1 - c0) for r0, r1, c0, c1 in tiles)
            ok = len(tiles) <= max_tiles and all(0 <= r0 < r1 <= rows_n and 0 <= c0 < c1 <= cols_n for r0, r1, c0, c1 in tiles)
            if ok:
                for r in range(rows_n):
                    for c in range(cols_n):
                        if _eval_mask_cell(spec, r, c):
                            cnt = sum(1 for r0, r1, c0, c1 in tiles if r0 <= r < r1 and c0 <= c < c1)
                            if cnt != 1:
                                ok = False
                                break
                    if not ok:
                        break
            mask_mode = str(spec.get("mask_mode", "causal"))
            if mask_mode == "causal":
                mask_def = "def replayMask (r c : Nat) : Bool := decide (c ≤ r)"
            elif mask_mode == "full":
                mask_def = "def replayMask (_ _ : Nat) : Bool := true"
            elif mask_mode == "lower_band":
                bw = _require_strict_int(spec["band_width"], 1, 65536, "spec.band_width")
                mask_def = f"def replayMask (r c : Nat) : Bool := decide (c ≤ r ∧ r - c < {bw})"
            else:
                mat_bool = [[bool(x) for x in r] for r in spec["mask"]]
                mat_lit = "[" + ", ".join(_fmt_bool_list(r) for r in mat_bool) + "]"
                mask_def = f"def replayMaskData : List (List Bool) := {mat_lit}\ndef replayMask (r c : Nat) : Bool := (replayMaskData.getD r []).getD c false"
            tiles_lit = "[" + ", ".join(f"Tile2D.mk {r0} {r1} {c0} {c1}" for r0, r1, c0, c1 in tiles) + "]"
            thm = "RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ExactTilingSchedule",
                "open RaceToZero.Families.ExactTilingSchedule",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 32768",
                mask_def,
                f"def replayTiles : List Tile2D := {tiles_lit}",
                f"theorem replay_check : checkExactMaskCover {rows_n} {cols_n} {max_tiles} replayMask replayTiles {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkExactMaskCover."), snippet, ["replay_check", thm], thm

        if alg_block == "groups":
            allowed_h = [_require_strict_int(v, 1, 1024, "allowed_height") for v in spec["allowed_heights"]]
            exp_counts = [_require_strict_int(v, 0, 10**6, "expected_count") for v in spec["expected_counts"]]
            groups = plan["groups"]
            cost = sum(int(g["tile_height"]) * int(g["tile_count"]) for g in groups)
            ok = (
                len(groups) == len(exp_counts)
                and all(
                    int(g["group_id"]) == idx
                    and int(g["actual_rows"]) == exp_counts[idx]
                    and int(g["tile_height"]) in allowed_h
                    and exp_counts[idx] <= int(g["tile_height"]) * int(g["tile_count"])
                    for idx, g in enumerate(groups)
                )
            )
            grp_lit = "[" + ", ".join(
                f"GroupTilePlan.mk {int(g['group_id'])} {int(g['actual_rows'])} {int(g['tile_height'])} {int(g['tile_count'])}"
                for g in groups
            ) + "]"
            thm = "RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.ExactTilingSchedule",
                "open RaceToZero.Families.ExactTilingSchedule",
                f"def replayGroups : List GroupTilePlan := {grp_lit}",
                f"theorem replay_check : checkGroupedPacking {_fmt_nat_list(allowed_h)} {_fmt_nat_list(exp_counts)} replayGroups {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkGroupedPacking."), snippet, ["replay_check", thm], thm

    if family == "BitwiseCodec" and alg_block == "codec":
        mode = str(plan["mode"])
        if mode == "bitpack":
            vals = [_require_strict_int(v, 0, (1 << 64) - 1, "val") for v in spec["values"]]
            bw = _require_strict_int(spec["bit_width"], 1, 64, "spec.bit_width")
            wb = _require_strict_int(spec["word_bits"], 1, 64, "spec.word_bits")
            max_words = _require_strict_int(spec["max_words"], 0, 4096, "spec.max_words")
            words = [_require_strict_int(w, 0, (1 << 64) - 1, "word") for w in plan["words"]]
            per_word = wb // bw
            decoded: list[int] = []
            for w in words:
                for j in range(per_word):
                    decoded.append((w >> (j * bw)) & ((1 << bw) - 1))
            ok = (
                1 <= bw <= wb
                and int(plan["bit_width"]) == bw
                and int(plan["length"]) == len(vals)
                and len(words) <= max_words
                and all(w < (1 << wb) for w in words)
                and decoded[: len(vals)] == vals
            )
            cost = len(words)
            thm = "RaceToZero.Families.BitwiseCodec.checkBitPack_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.BitwiseCodec",
                "open RaceToZero.Families.BitwiseCodec",
                f"def replayVals : List Nat := {_fmt_nat_list(vals)}",
                f"def replayWords : List Nat := {_fmt_nat_list(words)}",
                f"theorem replay_check : checkBitPack replayVals {bw} {wb} {max_words} replayWords {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkBitPack."), snippet, ["replay_check", thm], thm

        if mode == "delta":
            vals_i = [_require_strict_int(v, -10**12, 10**12, "val") for v in spec["values"]]
            max_abs = _require_strict_int(spec["max_abs_delta"], 0, 10**12, "spec.max_abs_delta")
            first = _require_strict_int(plan["first"], -10**12, 10**12, "first")
            deltas = [_require_strict_int(d, -10**12, 10**12, "delta") for d in plan["deltas"]]
            rec_vals = [] if not vals_i else [first]
            cur = first
            for d in deltas:
                cur += d
                rec_vals.append(cur)
            cost = _delta_bit_cost(first, deltas)
            ok = (
                int(plan["length"]) == len(vals_i)
                and len(deltas) == max(0, len(vals_i) - 1)
                and all(abs(d) <= max_abs for d in deltas)
                and rec_vals == vals_i
            )
            thm = "RaceToZero.Families.BitwiseCodec.checkDeltaCodec_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.BitwiseCodec",
                "open RaceToZero.Families.BitwiseCodec",
                f"def replayVals : List Int := {_fmt_int_list(vals_i)}",
                f"def replayDeltas : List Int := {_fmt_int_list(deltas)}",
                f"theorem replay_check : checkDeltaCodec replayVals {max_abs} {_fmt_int(first)} replayDeltas {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkDeltaCodec."), snippet, ["replay_check", thm], thm

        if mode == "rle":
            vals_i = [_require_strict_int(v, -10**12, 10**12, "val") for v in spec["values"]]
            max_runs = _require_strict_int(spec["max_runs"], 0, 4096, "spec.max_runs")
            runs = [[_require_strict_int(rv, -10**12, 10**12, "rv"), _require_strict_int(rc, 0, 4096, "rc")] for rv, rc in plan["runs"]]
            dec: list[int] = []
            for rv, rc in runs:
                dec.extend([rv] * rc)
            ok = (
                int(plan["length"]) == len(vals_i)
                and len(runs) <= max_runs
                and all(rc >= 1 for _, rc in runs)
                and dec == vals_i
            )
            cost = len(runs)
            runs_lit = "[" + ", ".join(f"({_fmt_int(rv)}, {rc})" for rv, rc in runs) + "]"
            thm = "RaceToZero.Families.BitwiseCodec.checkRleCodec_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.BitwiseCodec",
                "open RaceToZero.Families.BitwiseCodec",
                f"def replayVals : List Int := {_fmt_int_list(vals_i)}",
                f"def replayRuns : List (Int × Nat) := {runs_lit}",
                f"theorem replay_check : checkRleCodec replayVals {max_runs} replayRuns {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkRleCodec."), snippet, ["replay_check", thm], thm

    if family == "GraphDP" and alg_block == "witness":
        wkind = str(plan["kind"])
        if wkind == "shortest_path":
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            s = _require_strict_int(spec["s"], 0, 4096, "spec.s")
            t = _require_strict_int(spec["t"], 0, 4096, "spec.t")
            path = [_require_strict_int(v, 0, 4096, "path") for v in plan["path"]]
            pot = [_require_strict_int(v, 0, 10**12, "pot") for v in plan["pot"]]
            pw: int | None = None
            if path and path[-1] == t:
                tot = 0
                ok_p = True
                for a, b in zip(path, path[1:]):
                    hit = next((w for u, v, w in edges if u == a and v == b), None)
                    if hit is None:
                        ok_p = False
                        break
                    tot += hit
                if ok_p:
                    pw = tot
            wstar = pw if pw is not None else (pot[t] if t < len(pot) else 0)
            ok = (
                bool(path)
                and path[0] == s
                and s < len(pot)
                and t < len(pot)
                and pot[s] == 0
                and pot[t] == wstar
                and pw == wstar
                and all(u < len(pot) and v < len(pot) and pot[v] <= pot[u] + w for u, v, w in edges)
            )
            edges_lit = "[" + ", ".join(f"Edge.mk {u} {v} {w}" for u, v, w in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkShortestPathCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayEdges : List Edge := {edges_lit}",
                f"theorem replay_check : checkShortestPathCert replayEdges {s} {t} {_fmt_nat_list(path)} {_fmt_nat_list(pot)} {wstar} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, wstar, (None if ok else "Rejected by checkShortestPathCert."), snippet, ["replay_check", thm], thm

        if wkind == "apsp":
            n = _require_strict_int(spec["n"], 1, 128, "spec.n")
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            dist = plan["dist"]
            parent = plan["parent"]
            ok = len(dist) == n and len(parent) == n
            if ok:
                for s in range(n):
                    dr, pr = dist[s], parent[s]
                    if len(dr) != n or len(pr) != n or dr[s] != 0:
                        ok = False
                        break
                    for u, v, w in edges:
                        if dr[u] is not None and (dr[v] is None or dr[v] > dr[u] + w):
                            ok = False
                            break
                    if not ok:
                        break
                    for t in range(n):
                        if dr[t] is None:
                            continue
                        cur = t
                        rp = [t]
                        steps = 0
                        while cur != s and steps <= n:
                            pv = pr[cur]
                            if pv is None:
                                ok = False
                                break
                            rp.append(pv)
                            cur = pv
                            steps += 1
                        if not ok or cur != s:
                            ok = False
                            break
                        rp.reverse()
                        tot = 0
                        for a, b in zip(rp, rp[1:]):
                            hit = next((w for u, v, w in edges if u == a and v == b), None)
                            if hit is None:
                                ok = False
                                break
                            tot += hit
                        if not ok or tot != dr[t]:
                            ok = False
                            break
                    if not ok:
                        break
            cost = sum(int(d) for row in dist for d in row if d is not None)
            edges_lit = "[" + ", ".join(f"Edge.mk {u} {v} {w}" for u, v, w in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkAPSPCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 16384",
                f"def replayEdges : List Edge := {edges_lit}",
                f"def replayDist : List (List (Option Nat)) := {_fmt_opt_nat_matrix(dist)}",
                f"def replayParent : List (List (Option Nat)) := {_fmt_opt_nat_matrix(parent)}",
                f"theorem replay_check : checkAPSPCert {n} replayEdges replayDist replayParent = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkAPSPCert."), snippet, ["replay_check", thm], thm

        if wkind == "bellman_ford":
            n = _require_strict_int(spec["n"], 1, 128, "spec.n")
            s = _require_strict_int(spec["s"], 0, n - 1, "spec.s")
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            edges_lit = "[" + ", ".join(f"SignedEdge.mk {u} {v} {_fmt_int(w)}" for u, v, w in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkBellmanFordCert_sound"
            if plan["mode"] == "distances":
                dist_i = plan["dist"]
                parent_n = plan["parent"]
                ok = len(dist_i) == n and len(parent_n) == n and dist_i[s] == 0
                if ok:
                    for u, v, w in edges:
                        if dist_i[u] is not None and (dist_i[v] is None or dist_i[v] > dist_i[u] + w):
                            ok = False
                            break
                if ok:
                    for t in range(n):
                        if dist_i[t] is None:
                            continue
                        cur = t
                        rp = [t]
                        steps = 0
                        while cur != s and steps <= n:
                            pv = parent_n[cur]
                            if pv is None:
                                ok = False
                                break
                            rp.append(pv)
                            cur = pv
                            steps += 1
                        if not ok or cur != s:
                            ok = False
                            break
                        rp.reverse()
                        tot = 0
                        for a, b in zip(rp, rp[1:]):
                            hit = next((w for u, v, w in edges if u == a and v == b), None)
                            if hit is None:
                                ok = False
                                break
                            tot += hit
                        if not ok or tot != dist_i[t]:
                            ok = False
                            break
                cost = sum(abs(int(d)) for d in dist_i if d is not None)
                wit_lit = f"BellmanFordWitness.distances {_fmt_opt_int_list(dist_i)} {_fmt_opt_nat_list(parent_n)}"
            else:
                reach_p = [int(v) for v in plan["reachPath"]]
                cycle_p = [int(v) for v in plan["cyclePath"]]
                def _spw(p: list[int], tgt: int) -> int | None:
                    if not p or p[-1] != tgt:
                        return None
                    tot = 0
                    for a, b in zip(p, p[1:]):
                        hit = next((w for u, v, w in edges if u == a and v == b), None)
                        if hit is None:
                            return None
                        tot += hit
                    return tot
                ok = (
                    bool(reach_p) and bool(cycle_p)
                    and reach_p[0] == s and len(cycle_p) >= 2
                    and _spw(reach_p, cycle_p[0]) is not None
                    and (_spw(cycle_p, cycle_p[0]) is not None and (_spw(cycle_p, cycle_p[0]) or 0) < 0)
                )
                cost = max(0, len(cycle_p) - 1)
                wit_lit = f"BellmanFordWitness.negCycle {_fmt_nat_list(reach_p)} {_fmt_nat_list(cycle_p)}"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 16384",
                f"def replayEdges : List SignedEdge := {edges_lit}",
                f"def replayWit : BellmanFordWitness := {wit_lit}",
                f"theorem replay_check : checkBellmanFordCert {n} replayEdges {s} replayWit = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkBellmanFordCert."), snippet, ["replay_check", thm], thm

        if wkind == "max_flow":
            n = _require_strict_int(spec["n"], 2, 128, "spec.n")
            s = _require_strict_int(spec["s"], 0, n - 1, "spec.s")
            t = _require_strict_int(spec["t"], 0, n - 1, "spec.t")
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            flow = [int(f) for f in plan["flow"]]
            cut = [bool(c) for c in plan["cut"]]
            def _net_out(v: int) -> int:
                return sum(f for (u, _, _), f in zip(edges, flow) if u == v) - sum(f for (_, d, _), f in zip(edges, flow) if d == v)
            exp_flow = _net_out(s) if len(flow) == len(edges) else 0
            cut_cap = sum(cap for u, d, cap in edges if u < len(cut) and d < len(cut) and cut[u] and not cut[d])
            ok = (
                s != t
                and len(cut) == n and cut[s] is True and cut[t] is False
                and len(flow) == len(edges)
                and all(0 <= u < n and 0 <= d < n for u, d, _ in edges)
                and all(0 <= f <= cap for (_, _, cap), f in zip(edges, flow))
                and all(_net_out(v) == 0 for v in range(n) if v != s and v != t)
                and exp_flow >= 0 and exp_flow == cut_cap
            )
            cost = max(0, exp_flow)
            edges_lit = "[" + ", ".join(f"CapEdge.mk {u} {d} {cap}" for u, d, cap in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkMaxFlowMinCutCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayEdges : List CapEdge := {edges_lit}",
                f"theorem replay_check : checkMaxFlowMinCutCert {n} {s} {t} replayEdges {_fmt_nat_list(flow)} {_fmt_bool_list(cut)} {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkMaxFlowMinCutCert."), snippet, ["replay_check", thm], thm

        if wkind == "bipartite_matching":
            edges = [[int(e[0]), int(e[1])] for e in spec["edges"]]
            edge_set = {(l, r) for l, r in edges}
            matching = [[int(e[0]), int(e[1])] for e in plan["matching"]]
            cl = [int(x) for x in plan["coverLeft"]]
            cr = [int(x) for x in plan["coverRight"]]
            cost = len(matching)
            ok = (
                len(cl) + len(cr) == cost
                and all((l, r) in edge_set for l, r in matching)
                and len({l for l, _ in matching}) == cost
                and len({r for _, r in matching}) == cost
                and all((l in cl) or (r in cr) for l, r in edges)
            )
            thm = "RaceToZero.Families.GraphDP.checkBipartiteMatchingCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"theorem replay_check : checkBipartiteMatchingCert {_fmt_nat_pairs(edges)} {_fmt_nat_pairs(matching)} {_fmt_nat_list(cl)} {_fmt_nat_list(cr)} {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkBipartiteMatchingCert."), snippet, ["replay_check", thm], thm

        if wkind == "scc":
            n = _require_strict_int(spec["n"], 1, 128, "spec.n")
            num_comps = _require_strict_int(spec["num_comps"], 1, n, "spec.num_comps")
            edges = [[int(e[0]), int(e[1])] for e in spec["edges"]]
            edge_set = {(u, v) for u, v in edges}
            comp = [int(x) for x in plan["comp"]]
            topo = [int(x) for x in plan["topo"]]
            walks = [[int(x) for x in w] for w in plan["compWalks"]]
            pos = {c: i for i, c in enumerate(topo)}
            ok = (
                len(comp) == n
                and all(0 <= c < num_comps for c in comp)
                and sorted(topo) == list(range(num_comps))
                and len(walks) == num_comps
                and all(0 <= u < n and 0 <= v < n and pos[comp[u]] <= pos[comp[v]] for u, v in edges)
            )
            if ok:
                for c in range(num_comps):
                    verts = [v for v in range(n) if comp[v] == c]
                    w = walks[c]
                    if not verts or not w or w[0] != w[-1]:
                        ok = False
                        break
                    if not all((u, v) in edge_set for u, v in zip(w, w[1:])):
                        ok = False
                        break
                    if not all(v in w for v in verts) or not all(comp[v] == c for v in w):
                        ok = False
                        break
            cost = num_comps
            thm = "RaceToZero.Families.GraphDP.checkSCCCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"theorem replay_check : checkSCCCert {n} {num_comps} {_fmt_nat_pairs(edges)} {_fmt_nat_list(comp)} {_fmt_nat_list(topo)} {_fmt_nat_matrix(walks)} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkSCCCert."), snippet, ["replay_check", thm], thm

        if wkind == "triangle_count":
            n = _require_strict_int(spec["n"], 1, 128, "spec.n")
            edges = [[int(e[0]), int(e[1])] for e in spec["edges"]]
            edge_set = {(u, v) for u, v in edges} | {(v, u) for u, v in edges}
            expected_tris = [
                [a, b, c]
                for a in range(n)
                for b in range(a + 1, n)
                for c in range(b + 1, n)
                if (a, b) in edge_set and (b, c) in edge_set and (a, c) in edge_set
            ]
            tris = [[int(x) for x in t] for t in plan["triangles"]]
            ok = tris == expected_tris
            cost = len(tris)
            thm = "RaceToZero.Families.GraphDP.checkTriangleCountCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"theorem replay_check : checkTriangleCountCert {n} {_fmt_nat_pairs(edges)} {_fmt_nat_triples(tris)} {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkTriangleCountCert."), snippet, ["replay_check", thm], thm

        if wkind == "mst":
            n = _require_strict_int(spec["n"], 1, 128, "spec.n")
            edges = [[int(e[0]), int(e[1]), int(e[2])] for e in spec["edges"]]
            t_idx = [int(i) for i in plan["treeEdgeIndices"]]
            depth = [int(d) for d in plan["depth"]]
            pe = plan["parentEdge"]
            cpaths = [[int(v) for v in p] for p in plan["cyclePaths"]]
            ok = (
                len(set(t_idx)) == len(t_idx)
                and all(0 <= i < len(edges) for i in t_idx)
                and len(depth) == n and len(pe) == n and len(cpaths) == len(edges)
            )
            tree_edges = [edges[i] for i in t_idx if 0 <= i < len(edges)]
            if ok:
                for v in range(n):
                    if pe[v] is None:
                        continue
                    ei = pe[v]
                    if ei not in t_idx:
                        ok = False
                        break
                    eu, ev, _ = edges[ei]
                    if eu == v:
                        other = ev
                    elif ev == v:
                        other = eu
                    else:
                        ok = False
                        break
                    if depth[other] >= depth[v]:
                        ok = False
                        break
                for e_idx, (eu, ev, ew) in enumerate(edges):
                    cp = cpaths[e_idx]
                    if not cp or cp[0] != eu or cp[-1] != ev:
                        ok = False
                        break
                    for a, b in zip(cp, cp[1:]):
                        if not any(((te[0] == a and te[1] == b) or (te[0] == b and te[1] == a)) and te[2] <= ew for te in tree_edges):
                            ok = False
                            break
                    if not ok:
                        break
            cost = sum(te[2] for te in tree_edges)
            edges_lit = "[" + ", ".join(f"Edge.mk {u} {v} {w}" for u, v, w in edges) + "]"
            thm = "RaceToZero.Families.GraphDP.checkMSTCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 16384",
                f"def replayEdges : List Edge := {edges_lit}",
                f"theorem replay_check : checkMSTCert {n} replayEdges {_fmt_nat_list(t_idx)} {_fmt_nat_list(depth)} {_fmt_opt_nat_list(pe)} {_fmt_nat_matrix(cpaths)} {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkMSTCert."), snippet, ["replay_check", thm], thm

        if wkind == "stable_sort":
            keys = [int(k) for k in spec["keys"]]
            perm = [int(i) for i in plan["perm"]]
            ok = (
                len(perm) == len(keys)
                and sorted(perm) == list(range(len(keys)))
                and all(
                    (keys[a] < keys[b]) or (keys[a] == keys[b] and a < b)
                    for a, b in zip(perm, perm[1:])
                )
            )
            cost = len(keys)
            thm = "RaceToZero.Families.GraphDP.checkStableSortCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"theorem replay_check : checkStableSortCert {_fmt_int_list(keys)} {_fmt_nat_list(perm)} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkStableSortCert."), snippet, ["replay_check", thm], thm

        if wkind == "edit_distance":
            src = [int(x) for x in spec["src"]]
            tgt = [int(x) for x in spec["tgt"]]
            script_raw = plan["script"]
            dp = [[int(x) for x in r] for r in plan["dp"]]
            lean_ops_e: list[str] = []
            si = 0
            out_chars: list[int] = []
            cost = 0
            ok = True
            for op in script_raw:
                if op == "match":
                    lean_ops_e.append("EditOp.matchChar")
                    if si >= len(src):
                        ok = False
                    else:
                        out_chars.append(src[si])
                        si += 1
                elif op == "del":
                    lean_ops_e.append("EditOp.delChar")
                    cost += 1
                    if si >= len(src):
                        ok = False
                    else:
                        si += 1
                elif isinstance(op, list) and len(op) == 2 and op[0] == "sub":
                    c = int(op[1])
                    lean_ops_e.append(f"EditOp.subChar {c}")
                    cost += 1
                    if si >= len(src):
                        ok = False
                    else:
                        out_chars.append(c)
                        si += 1
                elif isinstance(op, list) and len(op) == 2 and op[0] == "ins":
                    c = int(op[1])
                    lean_ops_e.append(f"EditOp.insChar {c}")
                    cost += 1
                    out_chars.append(c)
                else:
                    raise ValidationError(f"Unsupported EditOp: {op!r}")
            ok = ok and si == len(src) and out_chars == tgt
            m, n = len(src), len(tgt)
            if ok:
                ok = len(dp) == m + 1 and all(len(r) == n + 1 for r in dp) and dp[0][0] == 0 and dp[m][n] == cost
            if ok:
                for i in range(m):
                    for j in range(n + 1):
                        if dp[i + 1][j] > dp[i][j] + 1:
                            ok = False
                for i in range(m + 1):
                    for j in range(n):
                        if dp[i][j + 1] > dp[i][j] + 1:
                            ok = False
                for i in range(m):
                    for j in range(n):
                        sc = 0 if src[i] == tgt[j] else 1
                        if dp[i + 1][j + 1] > dp[i][j] + sc:
                            ok = False
            thm = "RaceToZero.Families.GraphDP.checkOptimalEditDistanceCert_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphDP",
                "open RaceToZero.Families.GraphDP",
                f"def replayScript : List EditOp := [{', '.join(lean_ops_e)}]",
                f"def replayDP : List (List Nat) := {_fmt_nat_matrix(dp)}",
                f"theorem replay_check : checkOptimalEditDistanceCert {_fmt_nat_list(src)} {_fmt_nat_list(tgt)} replayScript replayDP {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Rejected by checkOptimalEditDistanceCert."), snippet, ["replay_check", thm], thm

    if family == "BitwiseCircuit" and alg_block == "bitdag":
        from checkers.families.bitwise_circuit import BitwiseCircuitCase, BitwiseCircuitChecker

        n_in = _require_strict_int(spec["num_inputs"], 1, 8, "spec.num_inputs")
        max_ops = _require_strict_int(spec["max_ops"], 0, 256, "spec.max_ops")
        cost_mode = str(spec["cost_mode"])
        if cost_mode not in ("total", "nonlinear"):
            raise ValidationError(f"Unsupported BitwiseCircuit cost_mode: {cost_mode!r}.")
        tt_len = 1 << n_in
        raw_targets = spec["target_truth_tables"]
        if not isinstance(raw_targets, list) or not (1 <= len(raw_targets) <= 16):
            raise ValidationError("spec.target_truth_tables must have 1..16 rows.")
        targets: tuple[tuple[int, ...], ...] = tuple(
            tuple(_require_strict_int(b, 0, 1, f"target[{oi}][{bi}]") for bi, b in enumerate(row))
            for oi, row in enumerate(raw_targets)
        )
        if any(len(row) != tt_len for row in targets):
            raise ValidationError(f"Every BitwiseCircuit target row must have length {tt_len}.")
        if "inputs" in plan and plan["inputs"] != n_in:
            raise ValidationError(f"bitdag inputs={plan['inputs']} != spec num_inputs={n_in}.")
        if "outputs" in plan and plan["outputs"] != len(targets):
            raise ValidationError(f"bitdag outputs={plan['outputs']} != spec outputs={len(targets)}.")
        if "cost_mode" in plan and plan["cost_mode"] != cost_mode:
            raise ValidationError(f"bitdag cost_mode={plan['cost_mode']!r} != spec cost_mode={cost_mode!r}.")

        bcase = BitwiseCircuitCase(
            race_id=rid,
            case_id=case_id,
            num_inputs=n_in,
            max_ops=max_ops,
            cost_mode=cost_mode,
            target_truth_tables=targets,
        )
        res = BitwiseCircuitChecker().verify_case(bcase, {"ops": plan["ops"], "out": plan["out"]})
        ok = res.valid
        cost = res.cost if res.cost is not None else 0
        raw_ops = plan["ops"]
        lean_ops: list[str] = []
        for idx, op in enumerate(raw_ops):
            if not isinstance(op, list) or len(op) < 2:
                raise ValidationError(f"bitdag ops[{idx}] malformed.")
            okind = op[0]
            if okind == "and" and len(op) == 3:
                l = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                r = _require_strict_int(op[2], 0, 512, f"ops[{idx}][2]")
                lean_ops.append(f"BitOp.andOp {l} {r}")
            elif okind == "or" and len(op) == 3:
                l = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                r = _require_strict_int(op[2], 0, 512, f"ops[{idx}][2]")
                lean_ops.append(f"BitOp.orOp {l} {r}")
            elif okind == "xor" and len(op) == 3:
                l = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                r = _require_strict_int(op[2], 0, 512, f"ops[{idx}][2]")
                lean_ops.append(f"BitOp.xorOp {l} {r}")
            elif okind == "not" and len(op) == 2:
                s = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                lean_ops.append(f"BitOp.notOp {s}")
            elif okind == "const" and len(op) == 2:
                cv = _require_strict_int(op[1], 0, 1, f"ops[{idx}][1]")
                lean_ops.append(f"BitOp.constOp {'true' if cv == 1 else 'false'}")
            else:
                raise ValidationError(f"Unsupported bitdag op[{idx}]: {op!r}.")
        out_ids = [_require_strict_int(v, 0, 512, f"out[{i}]") for i, v in enumerate(plan["out"])]
        target_bool_mat = [[bool(b) for b in row] for row in targets]
        mode_lean = ".total" if cost_mode == "total" else ".nonlinear"
        thm = "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.BitwiseCircuit",
            "open RaceToZero.Families.BitwiseCircuit",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 8192",
            f"def replayTarget : List (List Bool) := {_fmt_bool_matrix(target_bool_mat)}",
            f"def replayDag : BitDAG := {{ ops := [{', '.join(lean_ops)}], out := {_fmt_nat_list(out_ids)} }}",
            f"theorem replay_check : checkBitDAG {n_in} {max_ops} {mode_lean} replayTarget replayDag {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (res.error or "Rejected by BitwiseCircuit checker.")), snippet, ["replay_check", thm], thm

    if family == "TropicalCircuit" and alg_block == "tropdag":
        from checkers.families.tropical_circuit import (
            DEFAULT_MAX_CONST_ABS,
            TropicalCircuitCase,
            TropicalCircuitChecker,
        )

        n_in = _require_strict_int(spec["num_inputs"], 1, 16, "spec.num_inputs")
        max_ops = _require_strict_int(spec["max_ops"], 0, 256, "spec.max_ops")
        max_const_abs = _require_strict_int(spec.get("max_const_abs", DEFAULT_MAX_CONST_ABS), 0, 10_000, "spec.max_const_abs")
        semiring = str(spec["semiring"])
        if semiring not in ("min_plus", "max_plus"):
            raise ValidationError(f"Unsupported TropicalCircuit semiring: {semiring!r}.")
        raw_mat = spec["target_matrix"]
        if not isinstance(raw_mat, list) or not (1 <= len(raw_mat) <= 16):
            raise ValidationError("spec.target_matrix must have 1..16 rows.")
        mat: list[list[int | None]] = []
        for ri, row in enumerate(raw_mat):
            if not isinstance(row, list) or len(row) != n_in:
                raise ValidationError(f"spec.target_matrix[{ri}] must have length {n_in}.")
            mat.append([
                None if v is None else _require_strict_int(v, -10**9, 10**9, f"target_matrix[{ri}][{ci}]")
                for ci, v in enumerate(row)
            ])
        if "inputs" in plan and plan["inputs"] != n_in:
            raise ValidationError(f"tropdag inputs={plan['inputs']} != spec num_inputs={n_in}.")
        if "outputs" in plan and plan["outputs"] != len(mat):
            raise ValidationError(f"tropdag outputs={plan['outputs']} != spec outputs={len(mat)}.")
        if "semiring" in plan and plan["semiring"] != semiring:
            raise ValidationError(f"tropdag semiring={plan['semiring']!r} != spec semiring={semiring!r}.")

        tcase = TropicalCircuitCase(
            race_id=rid,
            case_id=case_id,
            num_inputs=n_in,
            max_ops=max_ops,
            semiring=semiring,
            target_matrix=tuple(tuple(r) for r in mat),
            max_const_abs=max_const_abs,
        )
        res = TropicalCircuitChecker().verify_case(tcase, {"ops": plan["ops"], "out": plan["out"]})
        ok = res.valid
        cost = res.cost if res.cost is not None else 0
        raw_ops = plan["ops"]
        lean_ops = []
        for idx, op in enumerate(raw_ops):
            if not isinstance(op, list) or len(op) != 3:
                raise ValidationError(f"tropdag ops[{idx}] malformed.")
            okind = op[0]
            if okind == "add":
                s = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                c = _require_strict_int(op[2], -max_const_abs, max_const_abs, f"ops[{idx}][2]")
                lean_ops.append(f"TropOp.addConst {s} {_fmt_int(c)}")
            elif okind == "min" and semiring == "min_plus":
                l = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                r = _require_strict_int(op[2], 0, 512, f"ops[{idx}][2]")
                lean_ops.append(f"TropOp.minOp {l} {r}")
            elif okind == "max" and semiring == "max_plus":
                l = _require_strict_int(op[1], 0, 512, f"ops[{idx}][1]")
                r = _require_strict_int(op[2], 0, 512, f"ops[{idx}][2]")
                lean_ops.append(f"TropOp.maxOp {l} {r}")
            else:
                raise ValidationError(f"Disallowed tropdag op[{idx}] {op!r} for semiring {semiring!r}.")
        out_ids = [_require_strict_int(v, 0, 512, f"out[{i}]") for i, v in enumerate(plan["out"])]
        checker_fn = "checkMinPlusDAG" if semiring == "min_plus" else "checkMaxPlusDAG"
        thm = (
            "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound"
            if semiring == "min_plus"
            else "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound"
        )
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.TropicalCircuit",
            "open RaceToZero.Families.TropicalCircuit",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 8192",
            f"def replayW : List (List (Option Int)) := {_fmt_opt_int_matrix(mat)}",
            f"def replayDag : TropDAG := {{ ops := [{', '.join(lean_ops)}], out := {_fmt_nat_list(out_ids)} }}",
            f"theorem replay_check : {checker_fn} {n_in} {max_ops} {max_const_abs} replayW replayDag {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (res.error or "Rejected by TropicalCircuit checker.")), snippet, ["replay_check", thm], thm

    if family == "MemorySchedule" and alg_block == "memsched":
        from checkers.families.memory_schedule import (
            MemNodeSpec,
            MemoryScheduleCase,
            MemoryScheduleChecker,
        )

        num_nodes = _require_strict_int(spec["num_nodes"], 1, 256, "spec.num_nodes")
        capacity = _require_strict_int(spec["capacity"], 1, 64, "spec.capacity")
        allow_recompute = spec["allow_recompute"]
        if type(allow_recompute) is not bool:
            raise ValidationError("spec.allow_recompute must be a boolean.")
        max_instrs = _require_strict_int(spec["max_instrs"], 1, 512, "spec.max_instrs")
        load_cost = _require_strict_int(spec["load_cost"], 0, 10**6, "spec.load_cost")
        store_cost = _require_strict_int(spec["store_cost"], 0, 10**6, "spec.store_cost")
        recompute_cost = _require_strict_int(spec["recompute_cost"], 0, 10**6, "spec.recompute_cost")
        raw_nodes = spec["nodes"]
        if not isinstance(raw_nodes, list) or len(raw_nodes) != num_nodes:
            raise ValidationError("spec.nodes length must equal spec.num_nodes.")
        parsed_nodes_ms: list[MemNodeSpec] = []
        lean_nodes_ms: list[str] = []
        for idx, rn in enumerate(raw_nodes):
            if not isinstance(rn, dict):
                raise ValidationError(f"spec.nodes[{idx}] must be an object.")
            nid = _require_strict_int(rn["id"], 0, 255, f"spec.nodes[{idx}].id")
            if nid != idx:
                raise ValidationError(f"spec.nodes[{idx}].id ({nid}) != {idx}.")
            deps_list: list[int] = []
            for d in rn["deps"]:
                dv = _require_strict_int(d, 0, 255, f"spec.nodes[{idx}].deps")
                if dv >= idx:
                    raise ValidationError(f"spec.nodes[{idx}].deps entry {dv} must be < {idx}.")
                deps_list.append(dv)
            deps = tuple(deps_list)
            is_in = rn["is_input"]
            is_out = rn["is_output"]
            if type(is_in) is not bool or type(is_out) is not bool:
                raise ValidationError(f"spec.nodes[{idx}] is_input/is_output must be booleans.")
            parsed_nodes_ms.append(MemNodeSpec(nid, deps, is_in, is_out))
            lean_nodes_ms.append(
                f"{{ id := {nid}, deps := {_fmt_nat_list(list(deps))}, "
                f"isInput := {'true' if is_in else 'false'}, isOutput := {'true' if is_out else 'false'} }}"
            )
        if "capacity" in plan and plan["capacity"] != capacity:
            raise ValidationError(f"memsched capacity={plan['capacity']} != spec capacity={capacity}.")
        if "allow_recompute" in plan and plan["allow_recompute"] != allow_recompute:
            raise ValidationError(
                f"memsched allow_recompute={plan['allow_recompute']!r} != spec allow_recompute={allow_recompute!r}."
            )

        mcase = MemoryScheduleCase(
            race_id=rid,
            case_id=case_id,
            num_nodes=num_nodes,
            capacity=capacity,
            allow_recompute=allow_recompute,
            max_instrs=max_instrs,
            load_cost=load_cost,
            store_cost=store_cost,
            recompute_cost=recompute_cost,
            nodes=tuple(parsed_nodes_ms),
        )
        res = MemoryScheduleChecker().verify_case(
            mcase,
            {"capacity": capacity, "allow_recompute": allow_recompute, "instrs": plan["instrs"]},
        )
        ok = res.valid
        cost = res.cost if res.cost is not None else 0
        lean_instrs: list[str] = []
        for idx, instr in enumerate(plan["instrs"]):
            if not isinstance(instr, list) or len(instr) != 2:
                raise ValidationError(f"memsched instrs[{idx}] malformed.")
            iop = instr[0]
            if iop not in ("load", "compute", "store", "evict"):
                raise ValidationError(f"Unsupported memsched instruction {iop!r}.")
            iid = _require_strict_int(instr[1], 0, 255, f"instrs[{idx}][1]")
            lean_instrs.append(f"MemInstr.{iop} {iid}")
        thm = "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.MemorySchedule",
            "open RaceToZero.Families.MemorySchedule",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 8192",
            "def replaySpec : MemScheduleSpec :=",
            f"  {{ numNodes := {num_nodes}, capacity := {capacity}, "
            f"allowRecompute := {'true' if allow_recompute else 'false'}, "
            f"maxInstrs := {max_instrs}, loadCost := {load_cost}, storeCost := {store_cost}, "
            f"recomputeCost := {recompute_cost}, nodes := [{', '.join(lean_nodes_ms)}] }}",
            f"def replayInstrs : List MemInstr := [{', '.join(lean_instrs)}]",
            f"theorem replay_check : checkMemSchedule replaySpec replayInstrs {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (res.error or "Rejected by MemorySchedule checker.")), snippet, ["replay_check", thm], thm

    if family == "FusionRematDAG" and alg_block == "fusion_remat_dag":
        from checkers.families.fusion_remat_dag import (
            FusionNodeSpec,
            FusionRematDAGCase,
            FusionRematDAGChecker,
        )

        num_nodes = _require_strict_int(spec["num_nodes"], 1, 256, "spec.num_nodes")
        capacity = _require_strict_int(spec["capacity"], 1, 256, "spec.capacity")
        allow_recompute = spec["allow_recompute"]
        if type(allow_recompute) is not bool:
            raise ValidationError("spec.allow_recompute must be a boolean.")
        max_instrs = _require_strict_int(spec["max_instrs"], 1, 512, "spec.max_instrs")
        load_unit_cost = _require_strict_int(spec["load_unit_cost"], 0, 10**6, "spec.load_unit_cost")
        store_unit_cost = _require_strict_int(spec["store_unit_cost"], 0, 10**6, "spec.store_unit_cost")
        raw_nodes = spec["nodes"]
        if not isinstance(raw_nodes, list) or len(raw_nodes) != num_nodes:
            raise ValidationError("spec.nodes length must equal spec.num_nodes.")
        parsed_nodes_fr: list[FusionNodeSpec] = []
        lean_nodes_fr: list[str] = []
        for idx, rn in enumerate(raw_nodes):
            if not isinstance(rn, dict):
                raise ValidationError(f"spec.nodes[{idx}] must be an object.")
            nid = _require_strict_int(rn["id"], 0, 255, f"spec.nodes[{idx}].id")
            if nid != idx:
                raise ValidationError(f"spec.nodes[{idx}].id ({nid}) != {idx}.")
            nsize = _require_strict_int(rn["size"], 1, 64, f"spec.nodes[{idx}].size")
            nrec = _require_strict_int(rn["recompute_cost"], 0, 10**6, f"spec.nodes[{idx}].recompute_cost")
            deps_list_fr: list[int] = []
            for d in rn["deps"]:
                dv = _require_strict_int(d, 0, 255, f"spec.nodes[{idx}].deps")
                if dv >= idx:
                    raise ValidationError(f"spec.nodes[{idx}].deps entry {dv} must be < {idx}.")
                deps_list_fr.append(dv)
            deps_fr = tuple(deps_list_fr)
            is_in = rn["is_input"]
            is_out = rn["is_output"]
            if type(is_in) is not bool or type(is_out) is not bool:
                raise ValidationError(f"spec.nodes[{idx}] is_input/is_output must be booleans.")
            parsed_nodes_fr.append(FusionNodeSpec(nid, deps_fr, nsize, nrec, is_in, is_out))
            lean_nodes_fr.append(
                f"{{ id := {nid}, deps := {_fmt_nat_list(list(deps_fr))}, "
                f"size := {nsize}, recomputeCost := {nrec}, "
                f"isInput := {'true' if is_in else 'false'}, isOutput := {'true' if is_out else 'false'} }}"
            )
        if "capacity" in plan and plan["capacity"] != capacity:
            raise ValidationError(f"fusion_remat_dag capacity={plan['capacity']} != spec capacity={capacity}.")
        if "allow_recompute" in plan and plan["allow_recompute"] != allow_recompute:
            raise ValidationError(
                f"fusion_remat_dag allow_recompute={plan['allow_recompute']!r} != spec allow_recompute={allow_recompute!r}."
            )

        fcase = FusionRematDAGCase(
            race_id=rid,
            case_id=case_id,
            num_nodes=num_nodes,
            capacity=capacity,
            allow_recompute=allow_recompute,
            max_instrs=max_instrs,
            load_unit_cost=load_unit_cost,
            store_unit_cost=store_unit_cost,
            nodes=tuple(parsed_nodes_fr),
        )
        res = FusionRematDAGChecker().verify_case(
            fcase,
            {"capacity": capacity, "allow_recompute": allow_recompute, "instrs": plan["instrs"]},
        )
        ok = res.valid
        cost = res.cost if res.cost is not None else 0
        lean_instrs_fr: list[str] = []
        for idx, instr in enumerate(plan["instrs"]):
            if not isinstance(instr, list) or len(instr) != 2:
                raise ValidationError(f"fusion_remat_dag instrs[{idx}] malformed.")
            iop = instr[0]
            if iop not in ("load", "compute", "store", "evict"):
                raise ValidationError(f"Unsupported fusion_remat_dag instruction {iop!r}.")
            iid = _require_strict_int(instr[1], 0, 255, f"instrs[{idx}][1]")
            lean_instrs_fr.append(f"FusionInstr.{iop} {iid}")
        thm = "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.FusionRematDAG",
            "open RaceToZero.Families.FusionRematDAG",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 8192",
            "def replaySpec : FusionDAGSpec :=",
            f"  {{ numNodes := {num_nodes}, capacity := {capacity}, "
            f"allowRecompute := {'true' if allow_recompute else 'false'}, "
            f"maxInstrs := {max_instrs}, loadUnitCost := {load_unit_cost}, storeUnitCost := {store_unit_cost}, "
            f"nodes := [{', '.join(lean_nodes_fr)}] }}",
            f"def replayInstrs : List FusionInstr := [{', '.join(lean_instrs_fr)}]",
            f"theorem replay_check : checkFusionRematDAG replaySpec replayInstrs {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (res.error or "Rejected by FusionRematDAG checker.")), snippet, ["replay_check", thm], thm

    if family == "CommunicationSchedule" and alg_block == "commsched":
        num_ranks = _require_strict_int(spec["num_ranks"], 2, 16, "spec.num_ranks")
        num_chunks = _require_strict_int(spec["num_chunks"], 1, 32, "spec.num_chunks")
        port_limit = _require_strict_int(spec["port_limit"], 1, 4, "spec.port_limit")
        max_rounds = _require_strict_int(spec["max_rounds"], 1, 64, "spec.max_rounds")
        max_transfers = _require_strict_int(spec["max_transfers"], 1, 512, "spec.max_transfers")
        alpha = _require_strict_int(spec["alpha"], 0, 10**6, "spec.alpha")
        raw_edges = spec["edges"]
        if not isinstance(raw_edges, list) or not raw_edges:
            raise ValidationError("spec.edges must be a non-empty list.")
        edges_cs: list[tuple[int, int, int]] = []
        edge_cost_map: dict[tuple[int, int], int] = {}
        for ei, re_item in enumerate(raw_edges):
            if not isinstance(re_item, list) or len(re_item) != 3:
                raise ValidationError(f"spec.edges[{ei}] must be [u, v, cost].")
            u = _require_strict_int(re_item[0], 0, num_ranks - 1, f"spec.edges[{ei}][0]")
            v = _require_strict_int(re_item[1], 0, num_ranks - 1, f"spec.edges[{ei}][1]")
            ec = _require_strict_int(re_item[2], 1, 10**6, f"spec.edges[{ei}][2]")
            if u == v:
                raise ValidationError(f"spec.edges[{ei}] self-loop ({u} -> {v}) is disallowed.")
            edges_cs.append((u, v, ec))
            edge_cost_map.setdefault((u, v), ec)
        max_mask_val = (1 << num_ranks) - 1
        def _parse_mask_grid(raw_g: Any, label: str) -> list[list[int]]:
            if not isinstance(raw_g, list) or len(raw_g) != num_ranks:
                raise ValidationError(f"{label} must have {num_ranks} rows.")
            grid: list[list[int]] = []
            for ri, row in enumerate(raw_g):
                if not isinstance(row, list) or len(row) != num_chunks:
                    raise ValidationError(f"{label}[{ri}] must have {num_chunks} entries.")
                grid.append([
                    _require_strict_int(m, 0, max_mask_val, f"{label}[{ri}][{ci}]")
                    for ci, m in enumerate(row)
                ])
            return grid
        init_masks = _parse_mask_grid(spec["init_masks"], "spec.init_masks")
        target_masks = _parse_mask_grid(spec["target_masks"], "spec.target_masks")
        if "ranks" in plan and plan["ranks"] != num_ranks:
            raise ValidationError(f"commsched ranks={plan['ranks']} != spec num_ranks={num_ranks}.")
        if "chunks" in plan and plan["chunks"] != num_chunks:
            raise ValidationError(f"commsched chunks={plan['chunks']} != spec num_chunks={num_chunks}.")
        raw_rounds = plan["rounds"]
        if not isinstance(raw_rounds, list):
            raise ValidationError("commsched plan.rounds must be a list.")
        parsed_rounds: list[list[tuple[str, int, int, int]]] = []
        total_xfers = 0
        for ri, rnd in enumerate(raw_rounds):
            if not isinstance(rnd, list):
                raise ValidationError(f"commsched rounds[{ri}] must be a list.")
            r_ops: list[tuple[str, int, int, int]] = []
            for oi, op in enumerate(rnd):
                if not isinstance(op, list) or len(op) != 4:
                    raise ValidationError(f"commsched rounds[{ri}][{oi}] malformed.")
                okind = op[0]
                if okind not in ("send", "reduce"):
                    raise ValidationError(f"Unsupported commsched op {okind!r}.")
                su = _require_strict_int(op[1], 0, num_ranks - 1, f"rounds[{ri}][{oi}].src")
                dv = _require_strict_int(op[2], 0, num_ranks - 1, f"rounds[{ri}][{oi}].dst")
                ch = _require_strict_int(op[3], 0, num_chunks - 1, f"rounds[{ri}][{oi}].chunk")
                r_ops.append((okind, su, dv, ch))
                total_xfers += 1
            parsed_rounds.append(r_ops)

        # Mirror CommunicationSchedule.lean `checkCommSchedule`
        cur_masks = [list(row) for row in init_masks]
        ok = len(parsed_rounds) <= max_rounds and total_xfers <= max_transfers
        bw_cost = 0
        err_msg: str | None = None
        if not ok:
            err_msg = "commsched exceeded max_rounds or max_transfers."
        if ok:
            for ri, r_ops in enumerate(parsed_rounds):
                sends_cnt = [0] * num_ranks
                recvs_cnt = [0] * num_ranks
                for _, su, dv, _ in r_ops:
                    sends_cnt[su] += 1
                    recvs_cnt[dv] += 1
                if any(c > port_limit for c in sends_cnt) or any(c > port_limit for c in recvs_cnt):
                    ok = False
                    err_msg = f"Round {ri} exceeded port_limit={port_limit}."
                    break
                prev_masks = [list(row) for row in cur_masks]
                sent_targets: set[tuple[int, int]] = set()
                any_targets: set[tuple[int, int]] = set()
                for okind, su, dv, ch in r_ops:
                    if su == dv or (su, dv) not in edge_cost_map:
                        ok = False
                        err_msg = f"Round {ri} used invalid link ({su} -> {dv})."
                        break
                    src_m = prev_masks[su][ch]
                    if src_m == 0:
                        ok = False
                        err_msg = f"Round {ri} sent empty chunk ({su}, {ch})."
                        break
                    tgt = (dv, ch)
                    if okind == "send":
                        if tgt in any_targets:
                            ok = False
                            err_msg = f"Round {ri} conflicting send write to {tgt}."
                            break
                        cur_masks[dv][ch] = src_m
                        sent_targets.add(tgt)
                        any_targets.add(tgt)
                    else:
                        if tgt in sent_targets:
                            ok = False
                            err_msg = f"Round {ri} mixed send and reduce to {tgt}."
                            break
                        dst_m = cur_masks[dv][ch]
                        if (dst_m & src_m) != 0:
                            ok = False
                            err_msg = f"Round {ri} non-disjoint reduce masks ({dst_m} & {src_m}) at {tgt}."
                            break
                        cur_masks[dv][ch] = dst_m | src_m
                        any_targets.add(tgt)
                    bw_cost += edge_cost_map[(su, dv)]
                if not ok:
                    break
        if ok:
            for r in range(num_ranks):
                for c in range(num_chunks):
                    tm = target_masks[r][c]
                    if tm != 0 and cur_masks[r][c] != tm:
                        ok = False
                        err_msg = f"Final mask mismatch at rank {r}, chunk {c}: got {cur_masks[r][c]}, expected {tm}."
                        break
                if not ok:
                    break
        cost = alpha * len(parsed_rounds) + bw_cost if ok else 0
        edges_lit = "[" + ", ".join(f"CommEdge.mk {u} {v} {ec}" for u, v, ec in edges_cs) + "]"
        rounds_lits = [
            "[" + ", ".join(
                f"CommOp.mk CommOpKind.{okind} {su} {dv} {ch}" for okind, su, dv, ch in r_ops
            ) + "]"
            for r_ops in parsed_rounds
        ]
        thm = "RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound"
        exp_b = "true" if ok else "false"
        snippet_lines = [
            "import RaceToZero.Families.CommunicationSchedule",
            "open RaceToZero.Families.CommunicationSchedule",
            "def replaySpec : CommSpec :=",
            f"  {{ numRanks := {num_ranks}, numChunks := {num_chunks}, "
            f"edges := {edges_lit}, portLimit := {port_limit}, "
            f"maxRounds := {max_rounds}, maxTransfers := {max_transfers}, alpha := {alpha}, "
            f"initMasks := {_fmt_nat_matrix(init_masks)}, targetMasks := {_fmt_nat_matrix(target_masks)} }}",
        ]
        for ri, rlit in enumerate(rounds_lits):
            snippet_lines.append(f"private def rnd_{ri} : List CommOp := {rlit}")
        rnames = ", ".join(f"rnd_{ri}" for ri in range(len(rounds_lits)))
        snippet_lines.extend([
            f"def replayRounds : List (List CommOp) := [{rnames}]",
            "set_option maxHeartbeats 16000000 in",
            "set_option maxRecDepth 16384 in",
            f"theorem replay_check : checkCommSchedule replaySpec replayRounds {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(snippet_lines)
        return ok, cost, (None if ok else (err_msg or "Rejected by CommunicationSchedule checker.")), snippet, ["replay_check", thm], thm

    if family == "BilinearTensor" and alg_block == "bilin_tensor":
        from checkers.families.bilinear_tensor import (
            MAX_BILIN_COEFF_ABS,
            MAX_BILIN_DENOM,
            MAX_BILIN_DIM,
            MAX_BILIN_RANK,
            BilinTensorEntry,
            BilinTerm,
            BilinearTensorCase,
            BilinearTensorChecker,
            compute_bilinear_add_ops,
        )

        n_a = _require_strict_int(spec["n_a"], 1, MAX_BILIN_DIM, "spec.n_a")
        n_b = _require_strict_int(spec["n_b"], 1, MAX_BILIN_DIM, "spec.n_b")
        n_c = _require_strict_int(spec["n_c"], 1, MAX_BILIN_DIM, "spec.n_c")
        max_rank = _require_strict_int(spec["max_rank"], 1, MAX_BILIN_RANK, "spec.max_rank")
        max_add_ops = _require_strict_int(spec["max_add_ops"], 0, 10**6, "spec.max_add_ops")
        max_coeff_abs = _require_strict_int(
            spec["max_coeff_abs"], 1, MAX_BILIN_COEFF_ABS, "spec.max_coeff_abs"
        )
        max_denom = _require_strict_int(
            spec.get("max_denom", 1000), 1, MAX_BILIN_DENOM, "spec.max_denom"
        )
        raw_entries = spec["entries"]
        if not isinstance(raw_entries, list) or not raw_entries:
            raise ValidationError("spec.entries must be a non-empty list.")
        entries_bt: list[BilinTensorEntry] = []
        seen_triples: set[tuple[int, int, int]] = set()
        for ei, raw_e in enumerate(raw_entries):
            if not isinstance(raw_e, list) or len(raw_e) != 4:
                raise ValidationError(f"spec.entries[{ei}] must be [a, b, c, coeff].")
            ea = _require_strict_int(raw_e[0], 0, n_a - 1, f"spec.entries[{ei}][0]")
            eb = _require_strict_int(raw_e[1], 0, n_b - 1, f"spec.entries[{ei}][1]")
            ec = _require_strict_int(raw_e[2], 0, n_c - 1, f"spec.entries[{ei}][2]")
            ev = _require_strict_int(raw_e[3], -MAX_BILIN_COEFF_ABS, MAX_BILIN_COEFF_ABS, f"spec.entries[{ei}][3]")
            if ev == 0:
                raise ValidationError(f"spec.entries[{ei}] coeff must be nonzero.")
            if (ea, eb, ec) in seen_triples:
                raise ValidationError(f"Duplicate spec tensor entry ({ea}, {eb}, {ec}).")
            seen_triples.add((ea, eb, ec))
            entries_bt.append(BilinTensorEntry(a=ea, b=eb, c=ec, coeff=ev))

        bcase = BilinearTensorCase(
            race_id=rid,
            case_id=case_id,
            n_a=n_a,
            n_b=n_b,
            n_c=n_c,
            entries=tuple(entries_bt),
            max_rank=max_rank,
            max_add_ops=max_add_ops,
            max_coeff_abs=max_coeff_abs,
            max_denom=max_denom,
        )
        res = BilinearTensorChecker().verify_case(bcase, plan)
        ok = res.valid
        denom_v = _require_strict_int(plan.get("denom", 1), 1, MAX_BILIN_DENOM, "plan.denom")
        raw_terms = plan.get("terms")
        if not isinstance(raw_terms, list) or not raw_terms or len(raw_terms) > MAX_BILIN_RANK:
            raise ValidationError("bilin_tensor plan.terms must be a non-empty bounded list.")
        parsed_terms: list[BilinTerm] = []
        for ti, rt in enumerate(raw_terms):
            if not isinstance(rt, dict):
                raise ValidationError(f"plan.terms[{ti}] must be a dict.")
            def _p_sv(raw_sv: Any, dim_lim: int, lbl: str) -> tuple[tuple[int, int], ...]:
                if not isinstance(raw_sv, list) or not raw_sv:
                    raise ValidationError(f"{lbl} must be non-empty list.")
                out_p: list[tuple[int, int]] = []
                for pi, p in enumerate(raw_sv):
                    if not isinstance(p, list) or len(p) != 2:
                        raise ValidationError(f"{lbl}[{pi}] malformed.")
                    out_p.append((
                        _require_strict_int(p[0], 0, dim_lim - 1, f"{lbl}[{pi}][0]"),
                        _require_strict_int(p[1], -MAX_BILIN_COEFF_ABS, MAX_BILIN_COEFF_ABS, f"{lbl}[{pi}][1]"),
                    ))
                return tuple(out_p)
            parsed_terms.append(BilinTerm(
                u=_p_sv(rt.get("u"), n_a, f"terms[{ti}].u"),
                v=_p_sv(rt.get("v"), n_b, f"terms[{ti}].v"),
                w=_p_sv(rt.get("w"), n_c, f"terms[{ti}].w"),
            ))
        rank_v = len(parsed_terms)
        add_ops_v = compute_bilinear_add_ops(n_c, parsed_terms)
        cost = rank_v if ok else 0

        def _fmt_sv(sv: tuple[tuple[int, int], ...]) -> str:
            return "[" + ", ".join(f"({i}, {_fmt_int(c)})" for i, c in sv) + "]"

        entries_lit = "[" + ", ".join(
            f"TensorEntry.mk {e.a} {e.b} {e.c} {_fmt_int(e.coeff)}" for e in entries_bt
        ) + "]"
        thm = "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound"
        snippet_lines = [
            "import RaceToZero.Families.BilinearTensor",
            "open RaceToZero.Families.BilinearTensor",
            "def replaySpec : BilinSpec :=",
            f"  {{ nA := {n_a}, nB := {n_b}, nC := {n_c}, entries := {entries_lit}, "
            f"maxRank := {max_rank}, maxAddOps := {max_add_ops}, "
            f"maxCoeffAbs := {max_coeff_abs}, maxDenom := {max_denom} }}",
        ]
        for ti, tm in enumerate(parsed_terms):
            snippet_lines.append(
                f"private def term_{ti} : BilinTerm := BilinTerm.mk {_fmt_sv(tm.u)} {_fmt_sv(tm.v)} {_fmt_sv(tm.w)}"
            )
        tnames = ", ".join(f"term_{ti}" for ti in range(len(parsed_terms)))
        snippet_lines.append(f"def replayTerms : List BilinTerm := [{tnames}]")
        if ok:
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_meta : checkBilinMeta replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = true := rfl",
            ])
            for c_idx in range(n_c):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_slice_{c_idx} : checkSliceFast replaySpec {denom_v} replayTerms {c_idx} = true := rfl",
                ])
            slice_list_lit = _fmt_nat_list(list(range(n_c)))
            slice_proof_tuple = ", ".join(f"replay_slice_{c_idx}" for c_idx in range(n_c))
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_slices : checkSlicesFastList replaySpec {denom_v} replayTerms (List.range {n_c}) = true := by",
                f"  have hrange : List.range {n_c} = {slice_list_lit} := rfl",
                "  rw [hrange]",
                "  simp only [checkSlicesFastList, Bool.and_eq_true, and_true]",
                (
                    f"  exact replay_slice_0"
                    if n_c == 1
                    else f"  exact ⟨{slice_proof_tuple}⟩"
                ),
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"theorem replay_check : checkBilinearTensor replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = true :=",
                f"  checkBilinearTensor_of_fast replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} replay_meta replay_slices",
            ])
        else:
            def _vec_valid(vec: tuple[tuple[int, int], ...], dim_lim: int) -> bool:
                if not vec:
                    return False
                prev = -1
                for idx, coeff in vec:
                    if idx <= prev or idx < 0 or idx >= dim_lim:
                        return False
                    if coeff == 0 or abs(coeff) > max_coeff_abs:
                        return False
                    prev = idx
                return True

            meta_ok = (
                1 <= denom_v <= max_denom
                and 1 <= rank_v <= max_rank
                and add_ops_v <= max_add_ops
                and all(
                    _vec_valid(tm.u, n_a) and _vec_valid(tm.v, n_b) and _vec_valid(tm.w, n_c)
                    for tm in parsed_terms
                )
            )
            mismatch = (res.details or {}).get("mismatch") if isinstance(res.details, dict) else None
            bad_c: int | None = None
            if (
                isinstance(mismatch, list)
                and len(mismatch) == 4
                and type(mismatch[2]) is int
                and 0 <= mismatch[2] < n_c
            ):
                bad_c = mismatch[2]
            if not meta_ok:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkBilinearTensor replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = false :=",
                    f"  checkBilinearTensor_false_of_meta_false replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} (by decide)",
                ])
            elif bad_c is not None:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_meta : checkBilinMeta replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = true := rfl",
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkBilinearTensor replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = false :=",
                    f"  checkBilinearTensor_false_of_sliceFast_false replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} {bad_c} replay_meta (by decide) rfl",
                ])
            else:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkBilinearTensor replaySpec {denom_v} replayTerms {rank_v} {add_ops_v} = false := by decide",
                ])
        snippet_lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(snippet_lines)
        return ok, cost, (None if ok else (res.error or "Rejected by BilinearTensor checker.")), snippet, ["replay_check", thm], thm

    if family == "CertifiedPolyApprox" and alg_block == "poly_approx":
        from checkers.families.certified_poly_approx import (
            DEFAULT_MAX_INTERVALS,
            DEFAULT_WORK_SCALE,
            MAX_POLY_COEFF_ABS,
            MAX_POLY_DEGREE,
            MAX_POLY_INTERVALS,
            MAX_POLY_SCALE,
            MAX_POLY_STEPS,
            CertifiedPolyApproxChecker,
            PolyApproxCase,
            total_matmuls,
            validate_poly_steps,
        )

        dom_scale = _require_strict_int(spec["domain_scale"], 1, MAX_POLY_SCALE, "spec.domain_scale")
        dom_lo = _require_strict_int(spec["domain_lo"], -MAX_POLY_COEFF_ABS, MAX_POLY_COEFF_ABS, "spec.domain_lo")
        dom_hi = _require_strict_int(spec["domain_hi"], dom_lo, MAX_POLY_COEFF_ABS, "spec.domain_hi")
        tgt_scale = _require_strict_int(spec["target_scale"], 1, MAX_POLY_SCALE, "spec.target_scale")
        raw_tgt = spec["target_coeffs"]
        if not isinstance(raw_tgt, list) or not raw_tgt or len(raw_tgt) > MAX_POLY_DEGREE + 1:
            raise ValidationError("spec.target_coeffs must have 1..10 integers.")
        tgt_coeffs = tuple(
            _require_strict_int(c, -MAX_POLY_COEFF_ABS, MAX_POLY_COEFF_ABS, f"spec.target_coeffs[{i}]")
            for i, c in enumerate(raw_tgt)
        )
        eps_num = _require_strict_int(spec["eps_num"], 0, MAX_POLY_COEFF_ABS, "spec.eps_num")
        eps_den = _require_strict_int(spec["eps_den"], 1, MAX_POLY_SCALE, "spec.eps_den")
        odd_only = spec.get("odd_only", True)
        if type(odd_only) is not bool:
            raise ValidationError("spec.odd_only must be a bool.")
        max_steps = _require_strict_int(spec["max_steps"], 1, MAX_POLY_STEPS, "spec.max_steps")
        max_degree = _require_strict_int(spec["max_degree"], 1, MAX_POLY_DEGREE, "spec.max_degree")
        max_matmuls = _require_strict_int(spec["max_matmuls"], 0, 256, "spec.max_matmuls")
        max_coeff_abs = _require_strict_int(spec["max_coeff_abs"], 1, MAX_POLY_COEFF_ABS, "spec.max_coeff_abs")
        work_scale = _require_strict_int(
            spec.get("work_scale", DEFAULT_WORK_SCALE), 1000, MAX_POLY_SCALE, "spec.work_scale"
        )
        max_intervals = _require_strict_int(
            spec.get("max_intervals", DEFAULT_MAX_INTERVALS), 1, MAX_POLY_INTERVALS, "spec.max_intervals"
        )

        pcase = PolyApproxCase(
            race_id=rid,
            case_id=case_id,
            domain_scale=dom_scale,
            domain_lo=dom_lo,
            domain_hi=dom_hi,
            target_scale=tgt_scale,
            target_coeffs=tgt_coeffs,
            eps_num=eps_num,
            eps_den=eps_den,
            odd_only=odd_only,
            max_steps=max_steps,
            max_degree=max_degree,
            max_matmuls=max_matmuls,
            max_coeff_abs=max_coeff_abs,
            work_scale=work_scale,
            max_intervals=max_intervals,
        )
        res = CertifiedPolyApproxChecker().verify_case(pcase, plan)
        ok = res.valid
        poly_scale = _require_strict_int(plan.get("scale"), 1, MAX_POLY_SCALE, "plan.scale")
        raw_steps = plan.get("steps")
        if not isinstance(raw_steps, list) or not raw_steps or len(raw_steps) > MAX_POLY_STEPS:
            raise ValidationError("poly_approx plan.steps must be a non-empty bounded list.")
        parsed_steps: list[tuple[int, ...]] = [
            tuple(
                _require_strict_int(c, -MAX_POLY_COEFF_ABS, MAX_POLY_COEFF_ABS, f"plan.steps[{si}][{ci}]")
                for ci, c in enumerate(st)
            )
            for si, st in enumerate(raw_steps)
        ]
        ok_meta, raw_cost, _ = validate_poly_steps(pcase, poly_scale, parsed_steps)
        cost = raw_cost if ok else 0
        expected_cost_lean = raw_cost if ok_meta else total_matmuls(odd_only, parsed_steps)

        if ok:
            raw_ivs = (res.details or {}).get("intervals", [])
            intervals_lean = [(int(iv[0]), int(iv[1])) for iv in raw_ivs]
        elif not ok_meta:
            intervals_lean = []
        else:
            # Covering failed: outer interval [lo_init, hi_init] covers [domain_lo, domain_hi]
            # and is guaranteed to fail checkSubinterval in O(1).
            lo_init = (dom_lo * work_scale) // dom_scale
            hi_init = -((-(dom_hi * work_scale)) // dom_scale)
            intervals_lean = [(lo_init, hi_init)]

        thm = "RaceToZero.Families.CertifiedPolyApprox.checkPolyApproxSchedule_sound"
        odd_lit = "true" if odd_only else "false"
        steps_lit = "[" + ", ".join(_fmt_int_list(list(st)) for st in parsed_steps) + "]"
        snippet_lines = [
            "import RaceToZero.Families.CertifiedPolyApprox",
            "open RaceToZero.Families.CertifiedPolyApprox",
            "def replaySpec : PolyApproxSpec :=",
            f"  {{ domainScale := {dom_scale}, domainLo := {_fmt_int(dom_lo)}, domainHi := {_fmt_int(dom_hi)}, "
            f"targetScale := {tgt_scale}, targetCoeffs := {_fmt_int_list(list(tgt_coeffs))}, "
            f"epsNum := {eps_num}, epsDen := {eps_den}, oddOnly := {odd_lit}, "
            f"maxSteps := {max_steps}, maxDegree := {max_degree}, maxMatmuls := {max_matmuls}, "
            f"maxCoeffAbs := {max_coeff_abs}, workScale := {work_scale}, maxIntervals := {max_intervals} }}",
            f"def replaySteps : List (List Int) := {steps_lit}",
        ]
        if ok:
            chunk_sz = 8
            iv_chunks = [intervals_lean[i : i + chunk_sz] for i in range(0, len(intervals_lean), chunk_sz)]
            for ci, chunk in enumerate(iv_chunks):
                clit = "[" + ", ".join(f"({_fmt_int(lo)}, {_fmt_int(hi)})" for lo, hi in chunk) + "]"
                snippet_lines.append(f"private def ivs_{ci} : List (Int × Int) := {clit}")
            if len(iv_chunks) == 1:
                snippet_lines.append("def replayIntervals : List (Int × Int) := ivs_0")
            else:
                iv_concat = " ++ ".join(f"ivs_{ci}" for ci in range(len(iv_chunks)))
                snippet_lines.append(f"def replayIntervals : List (Int × Int) := {iv_concat}")
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_meta : checkPolyApproxMeta replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} = true := rfl",
            ])
            for ci in range(len(iv_chunks)):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_ivs_{ci} : checkSubintervalsList replaySpec {poly_scale} replaySteps ivs_{ci} = true := rfl",
                ])
            if len(iv_chunks) == 1:
                comb_iv = "replay_ivs_0"
            else:
                # Right-associate with explicit list args so Lean never re-evaluates checkSubintervalsList during unification
                tail_expr = f"ivs_{len(iv_chunks) - 1}"
                comb_iv = f"replay_ivs_{len(iv_chunks) - 1}"
                for ci in range(len(iv_chunks) - 2, -1, -1):
                    comb_iv = f"(checkSubintervalsList_append replaySpec {poly_scale} replaySteps ivs_{ci} ({tail_expr}) replay_ivs_{ci} {comb_iv})"
                    tail_expr = f"ivs_{ci} ++ ({tail_expr})"
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_ivs : checkSubintervalsList replaySpec {poly_scale} replaySteps replayIntervals = true :=",
                f"  {comb_iv}",
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"theorem replay_check : checkPolyApproxSchedule replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} = true :=",
                f"  checkPolyApproxSchedule_intro replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} replay_meta replay_ivs",
            ])
        else:
            iv_lit = "[" + ", ".join(f"({_fmt_int(lo)}, {_fmt_int(hi)})" for lo, hi in intervals_lean) + "]"
            snippet_lines.append(f"def replayIntervals : List (Int × Int) := {iv_lit}")
            if not ok_meta:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkPolyApproxSchedule replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} = false :=",
                    f"  checkPolyApproxSchedule_false_of_meta_false replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} (by decide)",
                ])
            else:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkPolyApproxSchedule replaySpec {poly_scale} replaySteps replayIntervals {expected_cost_lean} = false := by decide",
                ])
        snippet_lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(snippet_lines)
        return ok, cost, (None if ok else (res.error or "Rejected by CertifiedPolyApprox checker.")), snippet, ["replay_check", thm], thm

    if family == "QuantizedLinear" and alg_block == "quant_linear":
        from checkers.families.quantized_linear import (
            MAX_QUANT_IO,
            MAX_QUANT_OPS,
            MAX_QUANT_SHIFT,
            QuantizedLinearCase,
            QuantizedLinearChecker,
            simulate_quant_linear_dag,
        )

        n_in = _require_strict_int(spec["n_in"], 1, MAX_QUANT_IO, "spec.n_in")
        n_out = _require_strict_int(spec["n_out"], 1, MAX_QUANT_IO, "spec.n_out")
        max_ops = _require_strict_int(spec["max_ops"], 0, MAX_QUANT_OPS, "spec.max_ops")
        max_depth = _require_strict_int(spec["max_depth"], 0, 128, "spec.max_depth")
        max_l1_norm = _require_strict_int(spec["max_l1_norm"], 1, 10**9, "spec.max_l1_norm")
        max_shift = _require_strict_int(spec.get("max_shift", MAX_QUANT_SHIFT), 0, MAX_QUANT_SHIFT, "spec.max_shift")
        raw_rows = spec["target_rows"]
        if not isinstance(raw_rows, list) or len(raw_rows) != n_out:
            raise ValidationError(f"spec.target_rows must have length n_out={n_out}.")
        target_rows: list[tuple[tuple[int, int], ...]] = []
        for ri, row in enumerate(raw_rows):
            if not isinstance(row, list):
                raise ValidationError(f"spec.target_rows[{ri}] must be a list.")
            parsed_r: list[tuple[int, int]] = []
            prev_c = -1
            for pi, pair in enumerate(row):
                if not isinstance(pair, list) or len(pair) != 2:
                    raise ValidationError(f"spec.target_rows[{ri}][{pi}] must be [col, coeff].")
                col_i = _require_strict_int(pair[0], 0, n_in - 1, f"spec.target_rows[{ri}][{pi}][0]")
                coef_v = _require_strict_int(pair[1], -10**9, 10**9, f"spec.target_rows[{ri}][{pi}][1]")
                if coef_v == 0 or col_i <= prev_c:
                    raise ValidationError(f"spec.target_rows[{ri}] must have strictly increasing cols and nonzero coeffs.")
                prev_c = col_i
                parsed_r.append((col_i, coef_v))
            target_rows.append(tuple(parsed_r))

        qcase = QuantizedLinearCase(
            race_id=rid,
            case_id=case_id,
            n_in=n_in,
            n_out=n_out,
            target_rows=tuple(target_rows),
            max_ops=max_ops,
            max_depth=max_depth,
            max_l1_norm=max_l1_norm,
            max_shift=max_shift,
        )
        res = QuantizedLinearChecker().verify_case(qcase, plan)
        ok = res.valid
        raw_ops = plan.get("ops")
        raw_out = plan.get("out")
        if not isinstance(raw_ops, list) or not isinstance(raw_out, list):
            raise ValidationError("quant_linear plan requires list 'ops' and 'out'.")
        if len(raw_ops) > MAX_QUANT_OPS:
            raise ValidationError(f"quant_linear op count {len(raw_ops)} exceeds ceiling {MAX_QUANT_OPS}.")
        parsed_ops: list[tuple[str, int, int | None]] = []
        for oi, op in enumerate(raw_ops):
            if not isinstance(op, list) or len(op) not in (2, 3):
                raise ValidationError(f"plan.ops[{oi}] malformed.")
            okind = op[0]
            if okind == "neg" and len(op) == 2:
                parsed_ops.append(("neg", _require_strict_int(op[1], 0, n_in + len(raw_ops), f"ops[{oi}][1]"), None))
            elif okind == "shl" and len(op) == 3:
                parsed_ops.append((
                    "shl",
                    _require_strict_int(op[1], 0, n_in + len(raw_ops), f"ops[{oi}][1]"),
                    _require_strict_int(op[2], 0, MAX_QUANT_SHIFT, f"ops[{oi}][2]"),
                ))
            elif okind in ("add", "sub") and len(op) == 3:
                parsed_ops.append((
                    okind,
                    _require_strict_int(op[1], 0, n_in + len(raw_ops), f"ops[{oi}][1]"),
                    _require_strict_int(op[2], 0, n_in + len(raw_ops), f"ops[{oi}][2]"),
                ))
            else:
                raise ValidationError(f"Unsupported quant_linear op {op!r}.")
        out_refs = [_require_strict_int(r, 0, n_in + len(raw_ops) + 10, f"out[{j}]") for j, r in enumerate(raw_out)]

        sim_ok, sim_cost, out_depth, sim_err, wit_nodes, _ = simulate_quant_linear_dag(qcase, parsed_ops, out_refs)
        assert sim_ok == ok
        cost = len(parsed_ops) if ok else 0
        exp_ops = len(parsed_ops)
        exp_depth = min(out_depth, max_depth) if ok else min(out_depth, max_depth)

        def _fmt_q_int(v: int) -> str:
            return f"Int.ofNat {v}" if v >= 0 else f"Int.negSucc {-v - 1}"

        def _fmt_q_sv(sv: tuple[tuple[int, int], ...]) -> str:
            return "[" + ", ".join(f"({i}, {_fmt_q_int(c)})" for i, c in sv) + "]"

        def _fmt_q_op(op_t: tuple[str, int, int | None]) -> str:
            knd, a, b = op_t
            if knd == "add":
                return f"QuantOp.add {a} {b}"
            if knd == "sub":
                return f"QuantOp.sub {a} {b}"
            if knd == "neg":
                return f"QuantOp.neg {a}"
            return f"QuantOp.shl {a} {b}"

        total_nodes = max(1, len(wit_nodes))
        t_depth = 1
        cap8 = 8
        while cap8 < total_nodes:
            t_depth += 1
            cap8 *= 8
        thm = "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound"

        # Emit each witness node as its own tiny private def so Lean never substitutes
        # unrelated sparse vectors during WTree.node projection in kernel reduction!
        def _build_wtree_expr(indices: list[int], level: int) -> str:
            if not indices:
                return "wEmpty"
            if level == t_depth:
                return f"(WTree.leaf nd_{indices[0]})"
            shift = 3 * level
            buckets: list[list[int]] = [[] for _ in range(8)]
            for idx in indices:
                buckets[(idx >> shift) & 7].append(idx)
            children = [_build_wtree_expr(b, level + 1) for b in buckets]
            if all(ch == "wEmpty" for ch in children):
                return "wEmpty"
            return "(WTree.node " + " ".join(children) + ")"

        snippet_lines = [
            "import RaceToZero.Families.QuantizedLinear",
            "open RaceToZero.Families.QuantizedLinear",
            "private def wEmpty : WTree (SparseVec × Nat) := WTree.leaf ([], 0)",
        ]
        # Chunk targetRows into defs of 16 so elaboration stays fast at 64x64
        row_chunk_sz = 16
        row_chunks = [target_rows[i : i + row_chunk_sz] for i in range(0, len(target_rows), row_chunk_sz)]
        for rci, rc in enumerate(row_chunks):
            rlit = "[" + ", ".join(_fmt_q_sv(r) for r in rc) + "]"
            snippet_lines.append(f"private def trows_{rci} : List SparseVec := {rlit}")
        trows_expr = " ++ ".join(f"trows_{rci}" for rci in range(len(row_chunks))) if row_chunks else "[]"
        snippet_lines.extend([
            "def replaySpec : QuantSpec :=",
            f"  {{ nIn := {n_in}, nOut := {n_out}, targetRows := {trows_expr}, "
            f"maxOps := {max_ops}, maxDepth := {max_depth}, maxL1Norm := {max_l1_norm}, maxShift := {max_shift} }}",
        ])

        op_chunk_sz = 32
        op_chunks = [parsed_ops[i : i + op_chunk_sz] for i in range(0, len(parsed_ops), op_chunk_sz)]
        for oci, oc in enumerate(op_chunks):
            olit = "[" + ", ".join(_fmt_q_op(op_t) for op_t in oc) + "]"
            snippet_lines.append(f"private def ops_{oci} : List QuantOp := {olit}")
        ops_expr = " ++ ".join(f"ops_{oci}" for oci in range(len(op_chunks))) if op_chunks else "[]"
        snippet_lines.append(f"def replayOps : List QuantOp := {ops_expr}")

        out_chunks = [out_refs[i : i + row_chunk_sz] for i in range(0, len(out_refs), row_chunk_sz)]
        for uci, uc in enumerate(out_chunks):
            snippet_lines.append(f"private def outs_{uci} : List Nat := {_fmt_nat_list(uc)}")
        outs_expr = " ++ ".join(f"outs_{uci}" for uci in range(len(out_chunks))) if out_chunks else "[]"
        snippet_lines.append(f"def replayOuts : List Nat := {outs_expr}")

        # Emit individual leaf defs nd_0 .. nd_{N-1}
        for idx0, (sv0, dp0) in enumerate(wit_nodes):
            snippet_lines.append(f"private def nd_{idx0} : SparseVec × Nat := ({_fmt_q_sv(sv0)}, {dp0})")

        # Split top 8-way root children into separate defs for fast elaboration
        all_node_ids = list(range(len(wit_nodes)))
        root_buckets: list[list[int]] = [[] for _ in range(8)]
        for idx in all_node_ids:
            root_buckets[idx & 7].append(idx)
        root_names: list[str] = []
        for bi in range(8):
            b_expr = _build_wtree_expr(root_buckets[bi], 1)
            b_name = f"wt_b_{bi}"
            snippet_lines.append(f"private def {b_name} : WTree (SparseVec × Nat) := {b_expr}")
            root_names.append(b_name)
        snippet_lines.append(
            "def replayTree : WTree (SparseVec × Nat) := WTree.node " + " ".join(root_names)
        )

        if ok:
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_meta : checkQuantMeta replaySpec replayOps replayOuts {exp_ops} {exp_depth} = true := rfl",
            ])
            # Inputs in chunks of 16
            in_chunk_sz = 16
            in_ranges = [(i, min(in_chunk_sz, n_in - i)) for i in range(0, n_in, in_chunk_sz)]
            for ici, (istart, icnt) in enumerate(in_ranges):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_in_{ici} : checkQuantInputs replayTree {t_depth} {istart} {icnt} = true := rfl",
                ])
            if len(in_ranges) == 1:
                comb_in = "replay_in_0"
            else:
                comb_in = "replay_in_0"
                cur_c = in_ranges[0][1]
                for ici in range(1, len(in_ranges)):
                    nxt_c = in_ranges[ici][1]
                    comb_in = f"(checkQuantInputs_append replayTree {t_depth} 0 {cur_c} {nxt_c} {comb_in} replay_in_{ici})"
                    cur_c += nxt_c
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_in : checkQuantInputs replayTree {t_depth} 0 {n_in} = true := {comb_in}",
            ])
            # Ops in chunks of 32 (right-associative `++`, explicit list args)
            if not op_chunks:
                snippet_lines.extend([
                    f"private theorem replay_ops : checkQuantOpsChunk replayTree {t_depth} {n_in} {max_shift} {max_l1_norm} {max_depth} 0 replayOps = true := rfl",
                ])
            else:
                offsets = []
                acc_o = 0
                for oc in op_chunks:
                    offsets.append(acc_o)
                    acc_o += len(oc)
                for oci in range(len(op_chunks)):
                    snippet_lines.extend([
                        "set_option maxHeartbeats 16000000 in",
                        "set_option maxRecDepth 32768 in",
                        f"private theorem replay_ops_{oci} : checkQuantOpsChunk replayTree {t_depth} {n_in} {max_shift} {max_l1_norm} {max_depth} {offsets[oci]} ops_{oci} = true := rfl",
                    ])
                tail_ops_expr = f"ops_{len(op_chunks) - 1}"
                comb_ops = f"replay_ops_{len(op_chunks) - 1}"
                for oci in range(len(op_chunks) - 2, -1, -1):
                    comb_ops = (
                        f"(checkQuantOpsChunk_append replayTree {t_depth} {n_in} {max_shift} {max_l1_norm} {max_depth} "
                        f"{offsets[oci]} ops_{oci} ({tail_ops_expr}) replay_ops_{oci} {comb_ops})"
                    )
                    tail_ops_expr = f"ops_{oci} ++ ({tail_ops_expr})"
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_ops : checkQuantOpsChunk replayTree {t_depth} {n_in} {max_shift} {max_l1_norm} {max_depth} 0 replayOps = true := {comb_ops}",
                ])
            # Outputs in chunks of 16 (right-associative `++`, explicit list args)
            tot_n_lit = n_in + len(parsed_ops)
            for uci in range(len(out_chunks)):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_out_{uci} : checkQuantOutputs replayTree {t_depth} {tot_n_lit} {exp_depth} outs_{uci} trows_{uci} = true := rfl",
                ])
            tail_outs_expr = f"outs_{len(out_chunks) - 1}"
            tail_rows_expr = f"trows_{len(out_chunks) - 1}"
            comb_out = f"replay_out_{len(out_chunks) - 1}"
            for uci in range(len(out_chunks) - 2, -1, -1):
                comb_out = (
                    f"(checkQuantOutputs_append replayTree {t_depth} {tot_n_lit} {exp_depth} "
                    f"outs_{uci} ({tail_outs_expr}) trows_{uci} ({tail_rows_expr}) replay_out_{uci} {comb_out})"
                )
                tail_outs_expr = f"outs_{uci} ++ ({tail_outs_expr})"
                tail_rows_expr = f"trows_{uci} ++ ({tail_rows_expr})"
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_out : checkQuantOutputs replayTree {t_depth} ({n_in} + replayOps.length) {exp_depth} replayOuts replaySpec.targetRows = true := {comb_out}",
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"theorem replay_check : checkQuantLinearDAG replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} = true :=",
                f"  checkQuantLinearDAG_intro replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} replay_meta replay_in replay_ops replay_out",
            ])
        else:
            meta_ok = len(out_refs) == n_out and len(parsed_ops) <= max_ops and exp_depth <= max_depth
            if not meta_ok:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkQuantLinearDAG replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} = false :=",
                    f"  checkQuantLinearDAG_false_of_meta_false replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} (by decide)",
                ])
            elif len(wit_nodes) < n_in + len(parsed_ops):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkQuantLinearDAG replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} = false :=",
                    f"  checkQuantLinearDAG_false_of_ops_false replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} (by decide)",
                ])
            else:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkQuantLinearDAG replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} = false :=",
                    f"  checkQuantLinearDAG_false_of_out_false replaySpec replayOps replayOuts replayTree {t_depth} {exp_ops} {exp_depth} (by decide)",
                ])
        snippet_lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(snippet_lines)
        return ok, cost, (None if ok else (res.error or sim_err or "Rejected by QuantizedLinear checker.")), snippet, ["replay_check", thm], thm

    if family == "DynamicMaskCover" and alg_block == "dyn_mask_cover":
        from checkers.families.dynamic_mask_cover import (
            MAX_DYN_MASK_DIM,
            MAX_DYN_MASK_TILES,
            DynamicMaskCoverCase,
            DynamicMaskCoverChecker,
            MaskTileSpec,
            compute_tile_cost,
        )

        num_q = _require_strict_int(spec["num_q"], 1, MAX_DYN_MASK_DIM, "spec.num_q")
        num_k = _require_strict_int(spec["num_k"], 1, MAX_DYN_MASK_DIM, "spec.num_k")
        raw_dq = spec["doc_ids_q"]
        raw_dk = spec["doc_ids_k"]
        if not isinstance(raw_dq, list) or len(raw_dq) != num_q:
            raise ValidationError(f"spec.doc_ids_q must have length num_q={num_q}.")
        if not isinstance(raw_dk, list) or len(raw_dk) != num_k:
            raise ValidationError(f"spec.doc_ids_k must have length num_k={num_k}.")
        doc_ids_q = tuple(_require_strict_int(v, 0, 10_000, f"spec.doc_ids_q[{i}]") for i, v in enumerate(raw_dq))
        doc_ids_k = tuple(_require_strict_int(v, 0, 10_000, f"spec.doc_ids_k[{i}]") for i, v in enumerate(raw_dk))
        causal = spec["causal"]
        if type(causal) is not bool:
            raise ValidationError("spec.causal must be a boolean.")
        window_radius = _require_strict_int(spec["window_radius"], 0, MAX_DYN_MASK_DIM, "spec.window_radius")
        raw_gk = spec.get("global_k", [])
        if not isinstance(raw_gk, list):
            raise ValidationError("spec.global_k must be a list.")
        global_k = tuple(_require_strict_int(v, 0, num_k - 1, f"spec.global_k[{i}]") for i, v in enumerate(raw_gk))
        raw_allowed = spec["allowed_tiles"]
        if not isinstance(raw_allowed, list) or not raw_allowed:
            raise ValidationError("spec.allowed_tiles must be a non-empty list of [h, w] pairs.")
        allowed_tiles: list[tuple[int, int]] = []
        for ai, pair in enumerate(raw_allowed):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValidationError(f"spec.allowed_tiles[{ai}] must be [h, w].")
            allowed_tiles.append((
                _require_strict_int(pair[0], 1, MAX_DYN_MASK_DIM, f"spec.allowed_tiles[{ai}][0]"),
                _require_strict_int(pair[1], 1, MAX_DYN_MASK_DIM, f"spec.allowed_tiles[{ai}][1]"),
            ))
        build_cost = _require_strict_int(spec["build_cost_per_tile"], 0, 1_000_000, "spec.build_cost_per_tile")
        meta_cost = _require_strict_int(spec["meta_read_cost"], 0, 1_000_000, "spec.meta_read_cost")
        partial_ovh = _require_strict_int(spec["partial_pred_overhead"], 0, 1_000_000, "spec.partial_pred_overhead")
        max_tiles = _require_strict_int(spec["max_tiles"], 1, MAX_DYN_MASK_TILES, "spec.max_tiles")
        max_cost = _require_strict_int(spec["max_cost"], 0, 1_000_000_000, "spec.max_cost")

        dcase = DynamicMaskCoverCase(
            race_id=rid,
            case_id=case_id,
            num_q=num_q,
            num_k=num_k,
            doc_ids_q=doc_ids_q,
            doc_ids_k=doc_ids_k,
            causal=causal,
            window_radius=window_radius,
            global_k=global_k,
            allowed_tiles=tuple(allowed_tiles),
            build_cost_per_tile=build_cost,
            meta_read_cost=meta_cost,
            partial_pred_overhead=partial_ovh,
            max_tiles=max_tiles,
            max_cost=max_cost,
        )
        res = DynamicMaskCoverChecker().verify_case(dcase, plan)
        ok = res.valid
        raw_tiles = plan.get("tiles")
        if not isinstance(raw_tiles, list) or len(raw_tiles) > MAX_DYN_MASK_TILES:
            raise ValidationError("dyn_mask_cover plan.tiles must be a bounded list.")
        parsed_tiles: list[MaskTileSpec] = []
        for ti, rt in enumerate(raw_tiles):
            if not isinstance(rt, dict):
                raise ValidationError(f"plan.tiles[{ti}] must be an object.")
            r0 = _require_strict_int(rt.get("r0"), 0, MAX_DYN_MASK_DIM, f"tiles[{ti}].r0")
            c0 = _require_strict_int(rt.get("c0"), 0, MAX_DYN_MASK_DIM, f"tiles[{ti}].c0")
            th = _require_strict_int(rt.get("h"), 1, MAX_DYN_MASK_DIM, f"tiles[{ti}].h")
            tw = _require_strict_int(rt.get("w"), 1, MAX_DYN_MASK_DIM, f"tiles[{ti}].w")
            is_partial = rt.get("kind") == "partial" if "kind" in rt else bool(rt.get("is_partial"))
            raw_res = rt.get("residual", [])
            if not isinstance(raw_res, list):
                raise ValidationError(f"tiles[{ti}].residual must be a list.")
            res_cells = tuple(
                (
                    _require_strict_int(c[0], 0, MAX_DYN_MASK_DIM, f"tiles[{ti}].residual[{ci}][0]"),
                    _require_strict_int(c[1], 0, MAX_DYN_MASK_DIM, f"tiles[{ti}].residual[{ci}][1]"),
                )
                for ci, c in enumerate(raw_res)
            )
            parsed_tiles.append(MaskTileSpec(r0=r0, c0=c0, h=th, w=tw, is_partial=is_partial, residual=res_cells))

        derived_cost = compute_tile_cost(dcase, parsed_tiles)
        claimed_cost = plan.get("claimed_cost")
        if claimed_cost is not None:
            claimed_cost = _require_strict_int(claimed_cost, 0, 1_000_000_000, "plan.claimed_cost")
        exp_cost = claimed_cost if claimed_cost is not None else derived_cost
        cost = derived_cost if ok else 0

        def _dm_nat_list(xs: tuple[int, ...] | list[int]) -> str:
            return "[" + ", ".join(str(x) for x in xs) + "]"

        def _dm_pair_list(ps: tuple[tuple[int, int], ...] | list[tuple[int, int]]) -> str:
            return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"

        def _dm_tile(t: MaskTileSpec) -> str:
            pb = "true" if t.is_partial else "false"
            return f"MaskTile.mk {t.r0} {t.c0} {t.h} {t.w} {pb} {_dm_pair_list(t.residual)}"

        thm = "RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound"
        snippet_lines = [
            "import RaceToZero.Families.DynamicMaskCover",
            "open RaceToZero.Families.DynamicMaskCover",
            "private def replaySpec : DynMaskSpec := DynMaskSpec.mk",
            f"  {num_q} {num_k}",
            f"  {_dm_nat_list(doc_ids_q)}",
            f"  {_dm_nat_list(doc_ids_k)}",
            f"  {'true' if causal else 'false'} {window_radius} {_dm_nat_list(global_k)}",
            f"  {_dm_pair_list(allowed_tiles)}",
            f"  {build_cost} {meta_cost} {partial_ovh} {max_tiles} {max_cost}",
        ]
        chunk_sz = 16
        t_chunks = [parsed_tiles[i : i + chunk_sz] for i in range(0, len(parsed_tiles), chunk_sz)]
        if not t_chunks:
            t_chunks = [[]]
        for ci, ch in enumerate(t_chunks):
            snippet_lines.append(
                f"private def tc_{ci} : List MaskTile := [" + ", ".join(_dm_tile(t) for t in ch) + "]"
            )
        if len(t_chunks) == 1:
            replay_tiles_expr = "tc_0"
        else:
            replay_tiles_expr = "tc_0"
            for ci in range(1, len(t_chunks)):
                replay_tiles_expr = f"({replay_tiles_expr} ++ tc_{ci})"
        snippet_lines.append(f"private def replayTiles : List MaskTile := {replay_tiles_expr}")

        if ok:
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem h_meta : checkDynMeta replaySpec replayTiles {exp_cost} = true := rfl",
            ])
            for ci in range(len(t_chunks)):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem h_tc_{ci} : allTilesOk replaySpec tc_{ci} = true := rfl",
                ])
            if len(t_chunks) == 1:
                snippet_lines.append("private theorem h_tiles : allTilesOk replaySpec replayTiles = true := h_tc_0")
            else:
                cur_expr = "tc_0"
                cur_thm = "h_tc_0"
                for ci in range(1, len(t_chunks)):
                    nxt_expr = f"({cur_expr} ++ tc_{ci})"
                    nxt_thm = f"h_ta_{ci}"
                    snippet_lines.append(
                        f"private theorem {nxt_thm} : allTilesOk replaySpec {nxt_expr} = true := "
                        f"allTilesOk_append replaySpec {cur_expr} tc_{ci} {cur_thm} h_tc_{ci}"
                    )
                    cur_expr = nxt_expr
                    cur_thm = nxt_thm
                snippet_lines.append(f"private theorem h_tiles : allTilesOk replaySpec replayTiles = true := {cur_thm}")
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                "private theorem h_disj : pairwiseDisjoint replayTiles = true := rfl",
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                "private theorem h_cnt : (totalSize replayTiles == activeCount replaySpec) = true := rfl",
                f"theorem replay_check : checkDynamicMaskCover replaySpec replayTiles {exp_cost} = true :=",
                f"  checkDynamicMaskCover_intro replaySpec replayTiles {exp_cost} h_meta h_tiles h_disj h_cnt",
            ])
        else:
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"theorem replay_check : checkDynamicMaskCover replaySpec replayTiles {exp_cost} = false := rfl",
            ])
        snippet_lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        snippet = "\n".join(snippet_lines)
        return ok, cost, (None if ok else (res.error or "Rejected by DynamicMaskCover checker.")), snippet, ["replay_check", thm], thm

    if family == "PolyDAGApprox" and alg_block == "poly_dag_approx":
        from math import isqrt

        def _ceil_div(a: int, b: int) -> int:
            return 0 if b == 0 else (a + b - 1) // b

        dom_scale = _require_strict_int(spec["domain_scale"], 1, 10**9, "spec.domain_scale")
        dom_lo = _require_strict_int(spec["domain_lo"], -(10**12), 10**12, "spec.domain_lo")
        dom_hi = _require_strict_int(spec["domain_hi"], dom_lo, 10**12, "spec.domain_hi")
        eps_num = _require_strict_int(spec["eps_num"], 0, 10**12, "spec.eps_num")
        eps_den = _require_strict_int(spec["eps_den"], 1, 10**9, "spec.eps_den")
        max_nodes = _require_strict_int(spec["max_nodes"], 1, 256, "spec.max_nodes")
        max_muls = _require_strict_int(spec["max_muls"], 0, 256, "spec.max_muls")
        max_terms = _require_strict_int(spec["max_terms"], 1, 64, "spec.max_terms")
        max_coeff_abs = _require_strict_int(spec["max_coeff_abs"], 1, 10**12, "spec.max_coeff_abs")
        max_denom = _require_strict_int(spec["max_denom"], 1, 10**12, "spec.max_denom")
        work_scale = _require_strict_int(spec.get("work_scale", 1_000_000), 10, 10**9, "spec.work_scale")
        max_intervals = _require_strict_int(spec.get("max_intervals", 256), 1, 1024, "spec.max_intervals")
        raw_targets = spec["targets"]
        if not isinstance(raw_targets, list) or not raw_targets or len(raw_targets) > 16:
            raise ValidationError("spec.targets must be a non-empty list of 1..16 target specs.")
        parsed_targets: list[tuple[str, int, int]] = []
        lean_targets: list[str] = []
        for ti, rt in enumerate(raw_targets):
            if rt == "sign_one":
                parsed_targets.append(("sign_one", 0, 1))
                lean_targets.append("TargetKind.signOne")
            elif rt == "inv_sqrt":
                parsed_targets.append(("inv_sqrt", 0, 1))
                lean_targets.append("TargetKind.invSqrt")
            elif rt == "smooth_clip":
                parsed_targets.append(("smooth_clip", 0, 1))
                lean_targets.append("TargetKind.smoothClip")
            elif isinstance(rt, dict) and rt.get("kind") == "spectral_filter":
                pn = _require_strict_int(rt["param_num"], 1, 10**12, f"spec.targets[{ti}].param_num")
                pd = _require_strict_int(rt["param_den"], 1, 10**12, f"spec.targets[{ti}].param_den")
                parsed_targets.append(("spectral_filter", pn, pd))
                lean_targets.append(f"TargetKind.spectralFilter {_fmt_int(pn)} {pd}")
            else:
                raise ValidationError(f"Unsupported PolyDAGApprox target spec at index {ti}: {rt!r}.")

        raw_nodes = plan.get("nodes")
        raw_outs = plan.get("outputs")
        if not isinstance(raw_nodes, list) or not raw_nodes or len(raw_nodes) > 256:
            raise ValidationError("poly_dag_approx plan.nodes must be a non-empty list (<= 256).")
        if not isinstance(raw_outs, list) or len(raw_outs) > 16:
            raise ValidationError("poly_dag_approx plan.outputs must be a list (<= 16).")
        parsed_nodes: list[dict[str, Any]] = []
        lean_pd_nodes: list[str] = []
        mul_cost = 0
        for ni, rn in enumerate(raw_nodes):
            if not isinstance(rn, dict):
                raise ValidationError(f"poly_dag_approx nodes[{ni}] must be an object.")
            nk = rn.get("kind")
            if nk == "var":
                parsed_nodes.append({"kind": "var"})
                lean_pd_nodes.append("PolyDAGNode.var")
            elif nk == "const":
                cn = _require_strict_int(rn["num"], -(10**12), 10**12, f"nodes[{ni}].num")
                cd = _require_strict_int(rn["den"], 1, 10**12, f"nodes[{ni}].den")
                parsed_nodes.append({"kind": "const", "num": cn, "den": cd})
                lean_pd_nodes.append(f"PolyDAGNode.const {_fmt_int(cn)} {cd}")
            elif nk == "mul":
                ai = _require_strict_int(rn["a"], 0, 255, f"nodes[{ni}].a")
                bi = _require_strict_int(rn["b"], 0, 255, f"nodes[{ni}].b")
                parsed_nodes.append({"kind": "mul", "a": ai, "b": bi})
                lean_pd_nodes.append(f"PolyDAGNode.mul {ai} {bi}")
                mul_cost += 1
            elif nk == "lincomb":
                raw_ts = rn.get("terms")
                if not isinstance(raw_ts, list) or not raw_ts or len(raw_ts) > 64:
                    raise ValidationError(f"poly_dag_approx nodes[{ni}].terms must be a non-empty list (<= 64).")
                ts_p: list[tuple[int, int, int]] = []
                ts_l: list[str] = []
                for tji, t_item in enumerate(raw_ts):
                    if not isinstance(t_item, list) or len(t_item) != 3:
                        raise ValidationError(f"nodes[{ni}].terms[{tji}] must be [idx, num, den].")
                    ti_v = _require_strict_int(t_item[0], 0, 255, f"nodes[{ni}].terms[{tji}][0]")
                    tn_v = _require_strict_int(t_item[1], -(10**12), 10**12, f"nodes[{ni}].terms[{tji}][1]")
                    td_v = _require_strict_int(t_item[2], 1, 10**12, f"nodes[{ni}].terms[{tji}][2]")
                    ts_p.append((ti_v, tn_v, td_v))
                    ts_l.append(f"LinTerm.mk {ti_v} {_fmt_int(tn_v)} {td_v}")
                parsed_nodes.append({"kind": "lincomb", "terms": ts_p})
                lean_pd_nodes.append(f"PolyDAGNode.lincomb [{', '.join(ts_l)}]")
            else:
                raise ValidationError(f"Unsupported poly_dag_approx node kind {nk!r}.")
        parsed_outs = [_require_strict_int(o, 0, 255, f"outputs[{oi}]") for oi, o in enumerate(raw_outs)]

        def _valid_target(tk: tuple[str, int, int]) -> bool:
            if tk[0] == "inv_sqrt":
                return dom_lo > 0
            if tk[0] == "spectral_filter":
                return tk[1] > 0 and tk[2] > 0
            return True

        spec_ok = (
            dom_scale > 0 and dom_lo <= dom_hi and eps_den > 0 and work_scale > 0
            and len(parsed_targets) > 0 and all(_valid_target(tk) for tk in parsed_targets)
        )
        nodes_ok = (
            len(parsed_nodes) <= max_nodes
            and mul_cost <= max_muls
            and len(parsed_outs) == len(parsed_targets)
            and all(o < len(parsed_nodes) for o in parsed_outs)
        )
        if nodes_ok:
            for ni, nd in enumerate(parsed_nodes):
                nk = nd["kind"]
                if nk == "const":
                    if not (0 < nd["den"] <= max_denom and abs(nd["num"]) <= max_coeff_abs):
                        nodes_ok = False
                        break
                elif nk == "mul":
                    if not (nd["a"] < ni and nd["b"] < ni):
                        nodes_ok = False
                        break
                elif nk == "lincomb":
                    ts_p = nd["terms"]
                    if not ts_p or len(ts_p) > max_terms:
                        nodes_ok = False
                        break
                    for tji, (ti_v, tn_v, td_v) in enumerate(ts_p):
                        if not (ti_v < ni and 0 < td_v <= max_denom and abs(tn_v) <= max_coeff_abs and tn_v != 0):
                            nodes_ok = False
                            break
                        if tji > 0 and ts_p[tji - 1][0] >= ti_v:
                            nodes_ok = False
                            break
                    if not nodes_ok:
                        break
        meta_ok = spec_ok and nodes_ok

        def _target_enclosure(tk: tuple[str, int, int], lo: int, hi: int, m0: int, r0: int) -> tuple[int, int] | None:
            kind, pn, pd = tk
            S = work_scale
            if kind == "sign_one":
                if lo > 0:
                    return (S, 0)
                if hi < 0:
                    return (-S, 0)
                return (0, S)
            if kind == "inv_sqrt":
                if lo <= 0:
                    return None
                s3 = S * S * S
                y_lo = isqrt(s3 // hi)
                s_hi_in = _ceil_div(s3, lo)
                y_hi_f = isqrt(s_hi_in)
                y_hi = y_hi_f + 1 if y_hi_f * y_hi_f < s_hi_in else y_hi_f
                if y_lo <= y_hi and hi * y_lo * y_lo <= s3 and s3 <= lo * y_hi * y_hi:
                    return ((y_lo + y_hi) // 2, (y_hi - y_lo + 1) // 2)
                return None
            if kind == "spectral_filter":
                if pn <= 0 or pd <= 0:
                    return None
                num_m = m0 * (S * S * pd)
                den_m = abs(m0) * abs(m0) * pd + pn * S * S
                t_m = num_m // den_m
                rem_m = abs(num_m - t_m * den_m)
                err_m = _ceil_div(rem_m, den_m)
                min_sq = 0 if (lo <= 0 <= hi) else min(abs(lo) ** 2, abs(hi) ** 2)
                d_min = min_sq * pd + pn * S * S
                max_abs = max(abs(lo), abs(hi))
                l_num = pn * S * S + max_abs * abs(m0) * pd
                err_lip = _ceil_div(r0 * l_num * (S * S * pd), d_min * den_m)
                return (t_m, err_m + err_lip)
            # smooth_clip
            num_m = m0 * S
            den_m = S + abs(m0)
            t_m = num_m // den_m
            rem_m = abs(num_m - t_m * den_m)
            err_m = _ceil_div(rem_m, den_m)
            d_min = 0 if (lo <= 0 <= hi) else min(abs(lo), abs(hi))
            err_lip = _ceil_div(r0 * S * S, (S + d_min) * (S + d_min))
            return (t_m, err_m + err_lip)

        def _check_iv(lo: int, hi: int) -> bool:
            if hi < lo:
                return False
            S = work_scale
            m0 = (lo + hi) // 2
            r0 = (abs(hi - lo) + 1) // 2
            if not (m0 - r0 <= lo and hi <= m0 + r0):
                return False
            envs: list[tuple[int, int, int, int]] = []  # (vM, vErr, lip, bound)
            for nd in parsed_nodes:
                nk = nd["kind"]
                if nk == "var":
                    envs.append((m0, 0, S, max(abs(lo), abs(hi))))
                elif nk == "const":
                    ns = nd["num"] * S
                    vm = ns // nd["den"]
                    rem = abs(ns - vm * nd["den"])
                    ve = _ceil_div(rem, nd["den"])
                    envs.append((vm, ve, 0, abs(vm) + ve))
                elif nk == "lincomb":
                    vm = ve = lip = bnd = 0
                    for ti_v, tn_v, td_v in reversed(nd["terms"]):
                        ev = envs[ti_v]
                        pm = tn_v * ev[0]
                        tm = pm // td_v
                        rm = abs(pm - tm * td_v)
                        vm = tm + vm
                        ve = _ceil_div(abs(tn_v) * ev[1] + rm, td_v) + ve
                        lip = _ceil_div(abs(tn_v) * ev[2], td_v) + lip
                        bnd = _ceil_div(abs(tn_v) * ev[3], td_v) + bnd
                    lip_b = abs(vm) + ve + _ceil_div(lip * r0, S)
                    envs.append((vm, ve, lip, min(bnd, lip_b)))
                else:
                    ea, eb = envs[nd["a"]], envs[nd["b"]]
                    pm = ea[0] * eb[0]
                    vm = pm // S
                    rm = abs(pm - vm * S)
                    ve = _ceil_div(ea[1] * (abs(eb[0]) + eb[1]) + abs(ea[0]) * eb[1] + rm, S)
                    lip = _ceil_div(ea[2] * eb[3] + (abs(ea[0]) + ea[1]) * eb[2], S)
                    dir_b = _ceil_div(ea[3] * eb[3], S)
                    lip_b = abs(vm) + ve + _ceil_div(lip * r0, S)
                    envs.append((vm, ve, lip, min(dir_b, lip_b)))
            for oi, tk in zip(parsed_outs, parsed_targets):
                e = envs[oi]
                te = _target_enclosure(tk, lo, hi, m0, r0)
                if te is None:
                    return False
                f_rad = e[1] + _ceil_div(e[2] * r0, S)
                total_err = f_rad + abs(e[0] - te[0]) + te[1]
                if total_err * eps_den > eps_num * S:
                    return False
            return True

        intervals_lean: list[tuple[int, int]] = []
        ok = False
        err_msg: str | None = None
        if not meta_ok:
            err_msg = "PolyDAGApprox specification or DAG structure invalid (or exceeded bounds)."
        else:
            lo_init = (dom_lo * work_scale) // dom_scale
            hi_init = -((-(dom_hi * work_scale)) // dom_scale)
            stack: list[tuple[int, int]] = [(lo_init, hi_init)]
            accepted_ivs: list[tuple[int, int]] = []
            while stack:
                if len(accepted_ivs) + len(stack) > max_intervals:
                    err_msg = f"PolyDAGApprox exceeded max_intervals={max_intervals} while proving error bound."
                    break
                cur_lo, cur_hi = stack.pop()
                if _check_iv(cur_lo, cur_hi):
                    accepted_ivs.append((cur_lo, cur_hi))
                elif cur_lo >= cur_hi:
                    err_msg = f"PolyDAGApprox failed error bound at grid point {cur_lo}/{work_scale}."
                    break
                else:
                    mid = (cur_lo + cur_hi) // 2
                    stack.append((mid, cur_hi))
                    stack.append((cur_lo, mid))
            else:
                ok = True
                intervals_lean = accepted_ivs
            if not ok:
                intervals_lean = [(lo_init, hi_init)]

        cost = mul_cost if ok else 0
        thm = "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound"
        snippet_lines = [
            "import RaceToZero.Families.PolyDAGApprox",
            "open RaceToZero.Families.PolyDAGApprox",
            "def replaySpec : PolyDAGSpec :=",
            f"  {{ domainScale := {dom_scale}, domainLo := {_fmt_int(dom_lo)}, domainHi := {_fmt_int(dom_hi)}, "
            f"epsNum := {eps_num}, epsDen := {eps_den}, targets := [{', '.join(lean_targets)}], "
            f"maxNodes := {max_nodes}, maxMuls := {max_muls}, maxTerms := {max_terms}, "
            f"maxCoeffAbs := {max_coeff_abs}, maxDenom := {max_denom}, "
            f"workScale := {work_scale}, maxIntervals := {max_intervals} }}",
            f"def replayDag : PolyDAG := {{ nodes := [{', '.join(lean_pd_nodes)}], outputs := {_fmt_nat_list(parsed_outs)} }}",
        ]
        if ok:
            chunk_sz = 8
            iv_chunks = [intervals_lean[i : i + chunk_sz] for i in range(0, len(intervals_lean), chunk_sz)]
            for ci, chunk in enumerate(iv_chunks):
                clit = "[" + ", ".join(f"({_fmt_int(lo)}, {_fmt_int(hi)})" for lo, hi in chunk) + "]"
                snippet_lines.append(f"private def ivs_{ci} : List (Int × Int) := {clit}")
            if len(iv_chunks) == 1:
                snippet_lines.append("def replayIntervals : List (Int × Int) := ivs_0")
            else:
                snippet_lines.append("def replayIntervals : List (Int × Int) := " + " ++ ".join(f"ivs_{ci}" for ci in range(len(iv_chunks))))
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                f"private theorem replay_meta : checkPolyDAGMeta replaySpec replayDag replayIntervals {mul_cost} = true := rfl",
            ])
            for ci in range(len(iv_chunks)):
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"private theorem replay_ivs_{ci} : checkSubintervalsList replaySpec replayDag ivs_{ci} = true := rfl",
                ])
            if len(iv_chunks) == 1:
                comb_iv = "replay_ivs_0"
            else:
                tail_expr = f"ivs_{len(iv_chunks) - 1}"
                comb_iv = f"replay_ivs_{len(iv_chunks) - 1}"
                for ci in range(len(iv_chunks) - 2, -1, -1):
                    comb_iv = f"(checkSubintervalsList_append replaySpec replayDag ivs_{ci} ({tail_expr}) replay_ivs_{ci} {comb_iv})"
                    tail_expr = f"ivs_{ci} ++ ({tail_expr})"
            snippet_lines.extend([
                "set_option maxHeartbeats 16000000 in",
                "set_option maxRecDepth 32768 in",
                "private theorem replay_ivs : checkSubintervalsList replaySpec replayDag replayIntervals = true :=",
                f"  {comb_iv}",
                f"theorem replay_check : checkPolyDAGApprox replaySpec replayDag replayIntervals {mul_cost} = true :=",
                f"  checkPolyDAGApprox_intro replaySpec replayDag replayIntervals {mul_cost} replay_meta replay_ivs",
            ])
        else:
            iv_lit = "[" + ", ".join(f"({_fmt_int(lo)}, {_fmt_int(hi)})" for lo, hi in intervals_lean) + "]"
            snippet_lines.append(f"def replayIntervals : List (Int × Int) := {iv_lit}")
            if not meta_ok:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkPolyDAGApprox replaySpec replayDag replayIntervals {mul_cost} = false :=",
                    f"  checkPolyDAGApprox_false_of_meta_false replaySpec replayDag replayIntervals {mul_cost} (by decide)",
                ])
            else:
                snippet_lines.extend([
                    "set_option maxHeartbeats 16000000 in",
                    "set_option maxRecDepth 32768 in",
                    f"theorem replay_check : checkPolyDAGApprox replaySpec replayDag replayIntervals {mul_cost} = false := by decide",
                ])
        snippet_lines.extend([
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (err_msg or "Rejected by PolyDAGApprox checker.")), "\n".join(snippet_lines), ["replay_check", thm], thm

    if family == "CoupledHierarchySchedule" and alg_block == "hier_schedule":
        num_nodes = _require_strict_int(spec["num_nodes"], 1, 512, "spec.num_nodes")
        reg_cap = _require_strict_int(spec["reg_capacity"], 1, 512, "spec.reg_capacity")
        sram_cap = _require_strict_int(spec["sram_capacity"], reg_cap, 4096, "spec.sram_capacity")
        allow_rec = spec["allow_recompute"]
        if type(allow_rec) is not bool:
            raise ValidationError("spec.allow_recompute must be a boolean.")
        max_instrs = _require_strict_int(spec["max_instrs"], 1, 1024, "spec.max_instrs")
        w_hbm = _require_strict_int(spec["w_hbm"], 0, 10**6, "spec.w_hbm")
        w_sram = _require_strict_int(spec["w_sram"], 0, 10**6, "spec.w_sram")
        w_remat = _require_strict_int(spec["w_remat"], 0, 10**6, "spec.w_remat")
        raw_nodes_h = spec["nodes"]
        if not isinstance(raw_nodes_h, list) or len(raw_nodes_h) != num_nodes:
            raise ValidationError("spec.nodes length must equal spec.num_nodes.")
        nodes_h: list[dict[str, Any]] = []
        lean_nodes_h: list[str] = []
        for idx, rn in enumerate(raw_nodes_h):
            if not isinstance(rn, dict):
                raise ValidationError(f"spec.nodes[{idx}] must be an object.")
            nid = _require_strict_int(rn["id"], 0, 511, f"spec.nodes[{idx}].id")
            if nid != idx:
                raise ValidationError(f"spec.nodes[{idx}].id ({nid}) != {idx}.")
            nsize = _require_strict_int(rn["size"], 1, sram_cap, f"spec.nodes[{idx}].size")
            nrec = _require_strict_int(rn["recompute_cost"], 0, 10**6, f"spec.nodes[{idx}].recompute_cost")
            deps_h = [_require_strict_int(d, 0, 511, f"spec.nodes[{idx}].deps") for d in rn["deps"]]
            if any(d >= idx for d in deps_h):
                raise ValidationError(f"spec.nodes[{idx}].deps must be strictly < {idx}.")
            is_in = rn["is_input"]
            is_out = rn["is_output"]
            if type(is_in) is not bool or type(is_out) is not bool:
                raise ValidationError(f"spec.nodes[{idx}] is_input/is_output must be booleans.")
            nodes_h.append({
                "id": nid, "deps": deps_h, "size": nsize,
                "recompute_cost": nrec, "is_input": is_in, "is_output": is_out,
            })
            lean_nodes_h.append(
                f"{{ id := {nid}, deps := {_fmt_nat_list(deps_h)}, size := {nsize}, "
                f"recomputeCost := {nrec}, isInput := {'true' if is_in else 'false'}, "
                f"isOutput := {'true' if is_out else 'false'} }}"
            )
        if "reg_capacity" in plan and plan["reg_capacity"] != reg_cap:
            raise ValidationError(f"hier_schedule reg_capacity={plan['reg_capacity']} != spec {reg_cap}.")
        if "sram_capacity" in plan and plan["sram_capacity"] != sram_cap:
            raise ValidationError(f"hier_schedule sram_capacity={plan['sram_capacity']} != spec {sram_cap}.")
        if "allow_recompute" in plan and plan["allow_recompute"] != allow_rec:
            raise ValidationError(f"hier_schedule allow_recompute={plan['allow_recompute']!r} != spec {allow_rec!r}.")
        raw_instrs_h = plan["instrs"]
        if not isinstance(raw_instrs_h, list):
            raise ValidationError("hier_schedule plan.instrs must be a list.")
        allowed_h = ("hbm_load", "hbm_store", "sram_load", "sram_store", "compute", "recompute", "free_reg", "free_sram")
        instrs_h: list[tuple[str, int]] = []
        for idx, ins in enumerate(raw_instrs_h):
            if not isinstance(ins, list) or len(ins) != 2 or ins[0] not in allowed_h:
                raise ValidationError(f"hier_schedule instrs[{idx}] malformed.")
            iid = _require_strict_int(ins[1], 0, 511, f"instrs[{idx}][1]")
            instrs_h.append((str(ins[0]), iid))

        # Mirror CoupledHierarchySchedule.lean `checkHierSchedule`
        in_hbm: list[int] = [n["id"] for n in nodes_h if n["is_input"]]
        in_sram: list[int] = []
        in_reg: list[int] = []
        computed: list[int] = []
        stored_outs: list[int] = []
        hbm_bytes = sram_bytes = recomp_ops = 0
        ok = 1 <= len(instrs_h) <= max_instrs
        err_msg = None if ok else f"hier_schedule length {len(instrs_h)} out of [1, {max_instrs}]."
        def _tbytes(xs: list[int]) -> int:
            return sum(nodes_h[i]["size"] for i in xs if 0 <= i < num_nodes)
        if ok:
            for step_i, (op, iid) in enumerate(instrs_h):
                if iid >= num_nodes:
                    ok, err_msg = False, f"Step {step_i} ({op} {iid}): node ID out of bounds."
                    break
                nd = nodes_h[iid]
                if op == "hbm_load":
                    if iid not in in_hbm or iid in in_sram or _tbytes(in_sram) + nd["size"] > sram_cap:
                        ok, err_msg = False, f"Step {step_i} (hbm_load {iid}): precondition or SRAM capacity violated."
                        break
                    in_sram.insert(0, iid)
                    hbm_bytes += nd["size"]
                elif op == "hbm_store":
                    if iid not in in_sram:
                        ok, err_msg = False, f"Step {step_i} (hbm_store {iid}): node not in SRAM."
                        break
                    if iid not in in_hbm:
                        in_hbm.insert(0, iid)
                    if iid not in stored_outs:
                        stored_outs.insert(0, iid)
                    hbm_bytes += nd["size"]
                elif op == "sram_load":
                    if iid not in in_sram or iid in in_reg or _tbytes(in_reg) + nd["size"] > reg_cap:
                        ok, err_msg = False, f"Step {step_i} (sram_load {iid}): precondition or Reg capacity violated."
                        break
                    in_reg.insert(0, iid)
                    sram_bytes += nd["size"]
                elif op == "sram_store":
                    if iid not in in_reg or iid in in_sram or _tbytes(in_sram) + nd["size"] > sram_cap:
                        ok, err_msg = False, f"Step {step_i} (sram_store {iid}): precondition or SRAM capacity violated."
                        break
                    in_sram.insert(0, iid)
                    sram_bytes += nd["size"]
                elif op == "compute":
                    if (nd["is_input"] or iid in computed or iid in in_reg
                            or _tbytes(in_reg) + nd["size"] > reg_cap
                            or any(d not in in_reg for d in nd["deps"])):
                        ok, err_msg = False, f"Step {step_i} (compute {iid}): dependency, uniqueness, or Reg capacity violated."
                        break
                    in_reg.insert(0, iid)
                    computed.insert(0, iid)
                elif op == "recompute":
                    if (not allow_rec or nd["is_input"] or iid not in computed or iid in in_reg
                            or _tbytes(in_reg) + nd["size"] > reg_cap
                            or any(d not in in_reg for d in nd["deps"])):
                        ok, err_msg = False, f"Step {step_i} (recompute {iid}): recompute disallowed, dep missing, or Reg capacity violated."
                        break
                    in_reg.insert(0, iid)
                    recomp_ops += nd["recompute_cost"]
                elif op == "free_reg":
                    if iid not in in_reg:
                        ok, err_msg = False, f"Step {step_i} (free_reg {iid}): node not in Registers."
                        break
                    in_reg.remove(iid)
                elif op == "free_sram":
                    if iid not in in_sram:
                        ok, err_msg = False, f"Step {step_i} (free_sram {iid}): node not in SRAM."
                        break
                    in_sram.remove(iid)
        if ok:
            missing_outs = [n["id"] for n in nodes_h if n["is_output"] and n["id"] not in stored_outs]
            if missing_outs:
                ok, err_msg = False, f"Missing HBM output store(s): {missing_outs}."
        cost = (w_hbm * hbm_bytes + w_sram * sram_bytes + w_remat * recomp_ops) if ok else 0
        lean_instrs_h = [f"HierInstr.{op} {iid}" for op, iid in instrs_h]
        thm = "RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.CoupledHierarchySchedule",
            "open RaceToZero.Families.CoupledHierarchySchedule",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 16384",
            "def replaySpec : HierDAGSpec :=",
            f"  {{ numNodes := {num_nodes}, regCapacity := {reg_cap}, sramCapacity := {sram_cap}, "
            f"allowRecompute := {'true' if allow_rec else 'false'}, maxInstrs := {max_instrs}, "
            f"wHbm := {w_hbm}, wSram := {w_sram}, wRemat := {w_remat}, "
            f"nodes := [{', '.join(lean_nodes_h)}] }}",
            f"def replayInstrs : List HierInstr := [{', '.join(lean_instrs_h)}]",
            f"theorem replay_check : checkHierSchedule replaySpec replayInstrs {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (err_msg or "Rejected by CoupledHierarchySchedule checker.")), snippet, ["replay_check", thm], thm

    if family == "JointCommComputeSchedule" and alg_block == "comm_comp_schedule":
        num_ranks = _require_strict_int(spec["num_ranks"], 1, 32, "spec.num_ranks")
        num_chunks = _require_strict_int(spec["num_chunks"], 1, 64, "spec.num_chunks")
        num_tasks = _require_strict_int(spec["num_tasks"], 0, 256, "spec.num_tasks")
        port_limit = _require_strict_int(spec["port_limit"], 1, 16, "spec.port_limit")
        compute_slots = _require_strict_int(spec["compute_slots"], 1, 64, "spec.compute_slots")
        max_events = _require_strict_int(spec["max_events"], 0, 1024, "spec.max_events")
        max_makespan = _require_strict_int(spec["max_makespan"], 0, 100_000, "spec.max_makespan")
        raw_csizes = spec.get("chunk_sizes", [])
        if not isinstance(raw_csizes, list) or (raw_csizes and len(raw_csizes) != num_chunks):
            raise ValidationError("spec.chunk_sizes must be empty or length num_chunks.")
        chunk_sizes = [_require_strict_int(s, 1, 10**6, f"spec.chunk_sizes[{i}]") for i, s in enumerate(raw_csizes)]
        raw_edges_cc = spec.get("edges", [])
        if not isinstance(raw_edges_cc, list):
            raise ValidationError("spec.edges must be a list.")
        edges_cc: list[tuple[int, int, int, int]] = []
        edge_map_cc: dict[tuple[int, int], tuple[int, int]] = {}
        for ei, e_item in enumerate(raw_edges_cc):
            if not isinstance(e_item, list) or len(e_item) != 4:
                raise ValidationError(f"spec.edges[{ei}] must be [src, dst, latency, bw_slots].")
            u = _require_strict_int(e_item[0], 0, num_ranks - 1, f"spec.edges[{ei}][0]")
            v = _require_strict_int(e_item[1], 0, num_ranks - 1, f"spec.edges[{ei}][1]")
            lat = _require_strict_int(e_item[2], 0, 10**6, f"spec.edges[{ei}][2]")
            bw = _require_strict_int(e_item[3], 0, 10**6, f"spec.edges[{ei}][3]")
            if u == v:
                raise ValidationError(f"spec.edges[{ei}] self-loop disallowed.")
            edges_cc.append((u, v, lat, bw))
            edge_map_cc.setdefault((u, v), (lat, bw))
        raw_tasks_cc = spec.get("tasks", [])
        if not isinstance(raw_tasks_cc, list) or len(raw_tasks_cc) != num_tasks:
            raise ValidationError("spec.tasks length must equal spec.num_tasks.")
        tasks_cc: list[dict[str, Any]] = []
        lean_tasks_cc: list[str] = []
        for ti, rt in enumerate(raw_tasks_cc):
            if not isinstance(rt, dict):
                raise ValidationError(f"spec.tasks[{ti}] must be an object.")
            tid = _require_strict_int(rt["id"], 0, num_tasks - 1, f"spec.tasks[{ti}].id")
            if tid != ti:
                raise ValidationError(f"spec.tasks[{ti}].id ({tid}) != {ti}.")
            trank = _require_strict_int(rt["rank"], 0, num_ranks - 1, f"spec.tasks[{ti}].rank")
            dc = [_require_strict_int(c, 0, num_chunks - 1, f"tasks[{ti}].deps_chunks") for c in rt.get("deps_chunks", [])]
            dt = [_require_strict_int(d, 0, num_tasks - 1, f"tasks[{ti}].deps_tasks") for d in rt.get("deps_tasks", [])]
            md = _require_strict_int(rt["min_dur"], 1, 100_000, f"spec.tasks[{ti}].min_dur")
            oc = [_require_strict_int(c, 0, num_chunks - 1, f"tasks[{ti}].out_chunks") for c in rt.get("out_chunks", [])]
            cs = _require_strict_int(rt.get("compute_slots", 1), 1, compute_slots, f"spec.tasks[{ti}].compute_slots")
            tasks_cc.append({
                "id": tid, "rank": trank, "deps_chunks": dc, "deps_tasks": dt,
                "min_dur": md, "out_chunks": oc, "compute_slots": cs,
            })
            lean_tasks_cc.append(
                f"{{ id := {tid}, rank := {trank}, depsChunks := {_fmt_nat_list(dc)}, "
                f"depsTasks := {_fmt_nat_list(dt)}, minDur := {md}, "
                f"outChunks := {_fmt_nat_list(oc)}, computeSlots := {cs} }}"
            )
        def _parse_rc_pairs(raw_p: Any, label: str) -> list[tuple[int, int]]:
            if not isinstance(raw_p, list):
                raise ValidationError(f"{label} must be a list of [rank, chunk].")
            out_p: list[tuple[int, int]] = []
            for pi, item in enumerate(raw_p):
                if not isinstance(item, list) or len(item) != 2:
                    raise ValidationError(f"{label}[{pi}] must be [rank, chunk].")
                out_p.append((
                    _require_strict_int(item[0], 0, num_ranks - 1, f"{label}[{pi}][0]"),
                    _require_strict_int(item[1], 0, num_chunks - 1, f"{label}[{pi}][1]"),
                ))
            return out_p
        init_chunks_cc = _parse_rc_pairs(spec.get("init_chunks", []), "spec.init_chunks")
        target_chunks_cc = _parse_rc_pairs(spec.get("target_chunks", []), "spec.target_chunks")
        target_tasks_cc = [
            _require_strict_int(t, 0, max(0, num_tasks - 1), f"spec.target_tasks[{i}]")
            for i, t in enumerate(spec.get("target_tasks", []))
        ] if num_tasks > 0 else []
        if spec.get("target_tasks") and num_tasks == 0:
            raise ValidationError("spec.target_tasks must be empty when num_tasks == 0.")

        if "ranks" in plan and plan["ranks"] != num_ranks:
            raise ValidationError(f"comm_comp_schedule ranks={plan['ranks']} != spec {num_ranks}.")
        if "chunks" in plan and plan["chunks"] != num_chunks:
            raise ValidationError(f"comm_comp_schedule chunks={plan['chunks']} != spec {num_chunks}.")
        if "tasks" in plan and plan["tasks"] != num_tasks:
            raise ValidationError(f"comm_comp_schedule tasks={plan['tasks']} != spec {num_tasks}.")
        raw_evs = plan.get("events", [])
        if not isinstance(raw_evs, list):
            raise ValidationError("comm_comp_schedule plan.events must be a list.")
        parsed_evs: list[dict[str, Any]] = []
        lean_evs: list[str] = []
        for ei, ev in enumerate(raw_evs):
            if not isinstance(ev, dict):
                raise ValidationError(f"events[{ei}] must be an object.")
            ek = ev.get("kind")
            ss = _require_strict_int(ev["start_slot"], 0, 100_000, f"events[{ei}].start_slot")
            dur = _require_strict_int(ev["dur"], 1, 100_000, f"events[{ei}].dur")
            if ek == "send":
                su = _require_strict_int(ev["src"], 0, num_ranks - 1, f"events[{ei}].src")
                dv = _require_strict_int(ev["dst"], 0, num_ranks - 1, f"events[{ei}].dst")
                ch = _require_strict_int(ev["chunk"], 0, num_chunks - 1, f"events[{ei}].chunk")
                parsed_evs.append({"kind": "send", "src": su, "dst": dv, "chunk": ch, "start_slot": ss, "dur": dur})
                lean_evs.append(f"CCEvent.send {su} {dv} {ch} {ss} {dur}")
            elif ek == "exec":
                rk = _require_strict_int(ev["rank"], 0, num_ranks - 1, f"events[{ei}].rank")
                tid = _require_strict_int(ev["task_id"], 0, max(0, num_tasks - 1), f"events[{ei}].task_id")
                if num_tasks == 0:
                    raise ValidationError(f"events[{ei}] exec event disallowed when num_tasks == 0.")
                parsed_evs.append({"kind": "exec", "rank": rk, "task_id": tid, "start_slot": ss, "dur": dur})
                lean_evs.append(f"CCEvent.exec {rk} {tid} {ss} {dur}")
            else:
                raise ValidationError(f"Unsupported comm_comp_schedule event kind {ek!r}.")

        # Mirror JointCommComputeSchedule.lean `checkCommCompSchedule`
        def _csize(c: int) -> int:
            return chunk_sizes[c] if c < len(chunk_sizes) else 1
        def _chunk_avail(r: int, c: int, t: int) -> bool:
            if (r, c) in init_chunks_cc:
                return True
            for ev in parsed_evs:
                end = ev["start_slot"] + ev["dur"]
                if end > t:
                    continue
                if ev["kind"] == "send" and ev["dst"] == r and ev["chunk"] == c:
                    return True
                if ev["kind"] == "exec" and ev["rank"] == r:
                    tk = tasks_cc[ev["task_id"]]
                    if tk["rank"] == r and c in tk["out_chunks"]:
                        return True
            return False
        def _task_avail(tid: int, t: int) -> bool:
            return any(
                ev["kind"] == "exec" and ev["task_id"] == tid and ev["start_slot"] + ev["dur"] <= t
                for ev in parsed_evs
            )
        exec_tids = [ev["task_id"] for ev in parsed_evs if ev["kind"] == "exec"]
        makespan = max((ev["start_slot"] + ev["dur"] for ev in parsed_evs), default=0)
        ok = len(parsed_evs) <= max_events and len(exec_tids) == len(set(exec_tids)) and makespan <= max_makespan
        err_msg = None if ok else "Exceeded max_events, max_makespan, or duplicate task execution."
        if ok:
            for ei, ev in enumerate(parsed_evs):
                if ev["kind"] == "send":
                    u, v, ch, ss, dur = ev["src"], ev["dst"], ev["chunk"], ev["start_slot"], ev["dur"]
                    if u == v or (u, v) not in edge_map_cc:
                        ok, err_msg = False, f"Event {ei} uses invalid link ({u} -> {v})."
                        break
                    lat, bw = edge_map_cc[(u, v)]
                    raw_d = lat + bw * _csize(ch)
                    min_d = 1 if raw_d == 0 else raw_d
                    if dur < min_d:
                        ok, err_msg = False, f"Event {ei} send dur {dur} < required {min_d}."
                        break
                    if not _chunk_avail(u, ch, ss):
                        ok, err_msg = False, f"Event {ei} chunk ({u}, {ch}) unavailable at slot {ss}."
                        break
                else:
                    rk, tid, ss, dur = ev["rank"], ev["task_id"], ev["start_slot"], ev["dur"]
                    tk = tasks_cc[tid]
                    if tk["rank"] != rk or dur < tk["min_dur"]:
                        ok, err_msg = False, f"Event {ei} exec task {tid} rank/min_dur mismatch."
                        break
                    if any(not _chunk_avail(rk, c, ss) for c in tk["deps_chunks"]):
                        ok, err_msg = False, f"Event {ei} exec task {tid} missing input chunk at slot {ss}."
                        break
                    if any(not _task_avail(dt, ss) for dt in tk["deps_tasks"]):
                        ok, err_msg = False, f"Event {ei} exec task {tid} missing dep task at slot {ss}."
                        break
        if ok:
            for ev in parsed_evs:
                t = ev["start_slot"]
                for r in range(num_ranks):
                    sp = sum(1 for e2 in parsed_evs if e2["kind"] == "send" and e2["src"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
                    rp = sum(1 for e2 in parsed_evs if e2["kind"] == "send" and e2["dst"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
                    cp = sum(tasks_cc[e2["task_id"]]["compute_slots"] for e2 in parsed_evs if e2["kind"] == "exec" and e2["rank"] == r and e2["start_slot"] <= t < e2["start_slot"] + e2["dur"])
                    if sp > port_limit or rp > port_limit or cp > compute_slots:
                        ok, err_msg = False, f"Capacity violation on rank {r} at slot {t} (send={sp}, recv={rp}, compute={cp})."
                        break
                if not ok:
                    break
        if ok:
            for r, c in target_chunks_cc:
                if not _chunk_avail(r, c, makespan):
                    ok, err_msg = False, f"Target chunk ({r}, {c}) not produced by makespan {makespan}."
                    break
        if ok:
            for tid in target_tasks_cc:
                if not _task_avail(tid, makespan):
                    ok, err_msg = False, f"Target task {tid} not completed by makespan {makespan}."
                    break

        cost = makespan if ok else 0
        edges_lit = "[" + ", ".join(f"TopoEdge.mk {u} {v} {lat} {bw}" for u, v, lat, bw in edges_cc) + "]"
        init_lit = "[" + ", ".join(f"({r}, {c})" for r, c in init_chunks_cc) + "]"
        tgt_c_lit = "[" + ", ".join(f"({r}, {c})" for r, c in target_chunks_cc) + "]"
        thm = "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound"
        exp_b = "true" if ok else "false"
        snippet = "\n".join([
            "import RaceToZero.Families.JointCommComputeSchedule",
            "open RaceToZero.Families.JointCommComputeSchedule",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 16384",
            "def replaySpec : CommCompSpec :=",
            f"  {{ numRanks := {num_ranks}, numChunks := {num_chunks}, numTasks := {num_tasks}, "
            f"portLimit := {port_limit}, computeSlots := {compute_slots}, "
            f"maxEvents := {max_events}, maxMakespan := {max_makespan}, "
            f"chunkSizes := {_fmt_nat_list(chunk_sizes)}, edges := {edges_lit}, "
            f"tasks := [{', '.join(lean_tasks_cc)}], initChunks := {init_lit}, "
            f"targetChunks := {tgt_c_lit}, targetTasks := {_fmt_nat_list(target_tasks_cc)} }}",
            f"def replayEvents : List CCEvent := [{', '.join(lean_evs)}]",
            f"theorem replay_check : checkCommCompSchedule replaySpec replayEvents {cost} = {exp_b} := by decide",
            "#print axioms replay_check",
            f"#print axioms {thm}",
            "",
        ])
        return ok, cost, (None if ok else (err_msg or "Rejected by JointCommComputeSchedule checker.")), snippet, ["replay_check", thm], thm

    if family == "GraphElimination" and alg_block == "graph_elim":
        mode = str(spec.get("mode") or submode or plan.get("mode") or "jacobian")
        plan_mode = str(plan.get("mode") or "")
        if plan_mode != mode:
            raise ValidationError(f"graph_elim mode mismatch: plan={plan_mode!r}, spec={mode!r}.")
        elim_order = [int(v) for v in (plan.get("order") or [])]
        if not elim_order:
            raise ValidationError("graph_elim order must be non-empty.")

        if mode == "jacobian":
            num_nodes = int(spec["num_nodes"])
            inputs = [int(v) for v in spec["inputs"]]
            outputs = [int(v) for v in spec["outputs"]]
            intermediates = [int(v) for v in spec["intermediates"]]
            raw_edges = [(int(e[0]), int(e[1]), int(e[2])) for e in spec["edges"]]
            # Mirror GraphElimination.lean runJacobianElim exactly.
            adj = list(raw_edges)
            total_cost = 0
            for v in elim_order:
                in_e = [e for e in adj if e[1] == v]
                out_e = [e for e in adj if e[0] == v]
                base = [e for e in adj if e[0] != v and e[1] != v]
                total_cost += len(in_e) * len(out_e)
                for ei in in_e:
                    for eo in out_e:
                        u, t, d = ei[0], eo[1], ei[2] * eo[2]
                        prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                        base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
                adj = base
            ok = (
                len(elim_order) == len(intermediates)
                and len(set(elim_order)) == len(elim_order)
                and set(elim_order) == set(intermediates)
            )
            cost = total_cost if ok else 0
            edges_lit = "[" + ", ".join(
                f"WEdge.mk {u} {t} ({w})" if w < 0 else f"WEdge.mk {u} {t} {w}"
                for u, t, w in raw_edges
            ) + "]"
            thm = "RaceToZero.Families.GraphElimination.checkJacobianElim_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphElimination",
                "open RaceToZero.Families.GraphElimination",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 16384",
                "def replaySpec : JacobianDAGSpec :=",
                f"  {{ numNodes := {num_nodes}, inputs := {_fmt_nat_list(inputs)}, "
                f"outputs := {_fmt_nat_list(outputs)}, intermediates := {_fmt_nat_list(intermediates)}, "
                f"edges := {edges_lit} }}",
                f"def replayOrder : List Nat := {_fmt_nat_list(elim_order)}",
                f"theorem replay_check : checkJacobianElim replaySpec replayOrder {cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, cost, (None if ok else "Invalid intermediate permutation for GraphElimination jacobian mode."), snippet, ["replay_check", thm], thm

        if mode == "fill_in":
            num_vertices = int(spec["num_vertices"])
            raw_uedges = [(min(int(e[0]), int(e[1])), max(int(e[0]), int(e[1]))) for e in spec["edges"]]
            active = list(raw_uedges)
            total_fill = 0
            total_flops = 0
            for v in elim_order:
                nbrs = [e[1] if e[0] == v else e[0] for e in active if e[0] == v or e[1] == v]
                d = len(nbrs)
                total_flops += d * (d + 1)
                active = [e for e in active if e[0] != v and e[1] != v]
                for idx_i in range(len(nbrs)):
                    for idx_j in range(idx_i + 1, len(nbrs)):
                        pair = (min(nbrs[idx_i], nbrs[idx_j]), max(nbrs[idx_i], nbrs[idx_j]))
                        if pair not in active:
                            active.insert(0, pair)
                            total_fill += 1
            ok = (
                len(elim_order) == num_vertices
                and len(set(elim_order)) == num_vertices
                and set(elim_order) == set(range(num_vertices))
                and not active
            )
            fill_cost = total_fill if ok else 0
            flop_cost = total_flops if ok else 0
            edges_lit = "[" + ", ".join(f"UEdge.mk {u} {v}" for u, v in raw_uedges) + "]"
            thm = "RaceToZero.Families.GraphElimination.checkFillInElim_sound"
            exp_b = "true" if ok else "false"
            snippet = "\n".join([
                "import RaceToZero.Families.GraphElimination",
                "open RaceToZero.Families.GraphElimination",
                "set_option maxHeartbeats 16000000",
                "set_option maxRecDepth 16384",
                "def replaySpec : FillInGraphSpec :=",
                f"  {{ numVertices := {num_vertices}, edges := {edges_lit} }}",
                f"def replayOrder : List Nat := {_fmt_nat_list(elim_order)}",
                f"theorem replay_check : checkFillInElim replaySpec replayOrder {fill_cost} {flop_cost} = {exp_b} := by decide",
                "#print axioms replay_check",
                f"#print axioms {thm}",
                "",
            ])
            return ok, fill_cost, (None if ok else "Invalid permutation for GraphElimination fill_in mode."), snippet, ["replay_check", thm], thm

        raise ValidationError(f"Unsupported GraphElimination mode {mode!r}.")

    from checkers import new_family_adapters as _nfa
    nf_res = _nfa.build_new_family_lean_snippet(
        family, alg_block, submode, rid, case_id, spec, plan, ValidationError
    )
    if nf_res is not None:
        return nf_res

    raise ValidationError(f"No Lean replay handler for ({rid}, family={family!r}, alg_block={alg_block!r}, submode={submode!r}).")


def replay_open_race(
    lowered: Any,
    *,
    timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    require_hard_isolation: bool | None = None,
    require_cgroup_limits: bool | None = None,
    isolation_policy: Any | None = None,
    open_races_path: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Kernel-replay a lowered Safe Bean v2 `#@kind alg` submission for any race in `open_races.json`."""
    from security import sandbox as rtz_sandbox

    open_reg = _load_open_race_registry(open_races_path)
    entry = open_reg.get(lowered.header_race)
    if entry is None:
        return _error_receipt(
            lowered.race_id,
            lowered.spec_version,
            lowered.lowered_ir_sha256,
            f"Race {lowered.header_race!r} is not open in open_races.json.",
            rejection_category="race_not_open",
            source_kind="sbean",
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            parser_mode="sbean_v2_alg",
        )
    try:
        ok, cost, plan_err, snippet, required_thms, master_thm = _build_open_race_snippet(
            entry, lowered.ir_dict["plan"]
        )
    except ValidationError as exc:
        return _error_receipt(
            lowered.race_id,
            lowered.spec_version,
            lowered.lowered_ir_sha256,
            str(exc),
            rejection_category="invalid_syntax",
            source_kind="sbean",
            canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256,
            case_id=lowered.case_id,
            parser_mode="sbean_v2_alg",
        )

    eff_policy = isolation_policy
    eff_isolation = False
    eff_cgroup = False
    if eff_policy is not None:
        eff_isolation = eff_policy.require_hard_isolation or eff_policy.require_network_isolation or eff_policy.require_fs_isolation
        eff_cgroup = eff_policy.require_cgroup_limits
    else:
        eff_isolation = rtz_sandbox.is_production_isolation_required() if require_hard_isolation is None else require_hard_isolation
        eff_cgroup = rtz_sandbox.is_production_isolation_required() if require_cgroup_limits is None else require_cgroup_limits
        if eff_isolation and eff_cgroup:
            eff_policy = rtz_sandbox.production_isolation_policy(wall_timeout_seconds=timeout_seconds, cpu_seconds=max(5, timeout_seconds))
        elif eff_isolation or eff_cgroup:
            eff_policy = rtz_sandbox.development_isolation_policy(
                require_hard_isolation=eff_isolation,
                require_network_isolation=eff_isolation,
                require_fs_isolation=eff_isolation,
                require_cgroup_limits=eff_cgroup,
                wall_timeout_seconds=timeout_seconds,
                cpu_seconds=max(5, timeout_seconds),
            )
    iso_receipt = rtz_sandbox.evaluate_isolation_policy(eff_policy)
    iso_dict = iso_receipt.to_dict()
    if (eff_isolation or eff_cgroup) and iso_receipt.sandbox_status == "unavailable":
        return _error_receipt(
            lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
            f"sandbox_unavailable: {iso_receipt.reason}", isolation_receipt=iso_dict,
            source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
        )

    try:
        lake = _CHECK_AXIOMS.find_lake_binary()
        lean_version = _detect_lean_version()
    except (FileNotFoundError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return _error_receipt(
            lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
            f"Lean toolchain unavailable: {exc}", isolation_receipt=iso_dict,
            source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
        )
    if EXPECTED_LEAN_VERSION not in lean_version:
        return _error_receipt(
            lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
            f"Unexpected Lean version '{lean_version}'; expected {EXPECTED_LEAN_VERSION}.",
            lean_version=lean_version, isolation_receipt=iso_dict,
            source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
        )

    if eff_isolation or eff_cgroup:
        lean_sysroot = _detect_lean_sysroot(lake)
        lean_lib_dir = (_LEAN_DIR / ".lake" / "build" / "lib").resolve()
        assert eff_policy is not None
        sb = rtz_sandbox.run_isolated_cpu_command(
            ["/opt/rtz-lean/bin/lean", "/work/Replay.lean"],
            workdir_files={"Replay.lean": snippet},
            isolation_policy=eff_policy,
            trusted_toolchain_binds=((str(lean_sysroot), "/opt/rtz-lean"), (str(lean_lib_dir), "/opt/rtz-lean-lib")),
            extra_env={"LEAN_PATH": "/opt/rtz-lean-lib"},
        )
        iso_dict = sb.isolation_receipt.to_dict() if sb.isolation_receipt is not None else iso_dict
        combined = "\n".join(part for part in (sb.stdout, sb.stderr) if part)
        if sb.status != "completed" or sb.returncode != 0:
            return _error_receipt(
                lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
                f"Lean replay failed ({sb.status}, exit {sb.returncode}): {combined.strip() or sb.reason}",
                lean_version=lean_version, isolation_receipt=iso_dict,
                source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
                lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
            )
    else:
        try:
            with tempfile.TemporaryDirectory(prefix="rtz_replay_open_") as tmpdir:
                sp = pathlib.Path(tmpdir) / "Replay.lean"
                sp.write_text(snippet, encoding="utf-8")
                proc = subprocess.run(
                    [lake, "env", "lean", str(sp)],
                    cwd=_LEAN_DIR,
                    capture_output=True,
                    text=True,
                    timeout=timeout_seconds,
                    check=False,
                )
        except subprocess.TimeoutExpired:
            return _error_receipt(
                lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
                f"Lean replay timed out after {timeout_seconds}s.",
                lean_version=lean_version, isolation_receipt=iso_dict,
                source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
                lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
            )
        combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part)
        if proc.returncode != 0:
            return _error_receipt(
                lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
                f"Lean replay failed (exit {proc.returncode}): {combined.strip()}",
                lean_version=lean_version, isolation_receipt=iso_dict,
                source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
                lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
            )

    parsed_axioms, axiom_errors = _CHECK_AXIOMS.verify_axioms_output(combined, set(required_thms))
    if axiom_errors:
        return _error_receipt(
            lowered.race_id, lowered.spec_version, lowered.lowered_ir_sha256,
            "Axiom check failed: " + "; ".join(axiom_errors),
            lean_version=lean_version, isolation_receipt=iso_dict,
            source_kind="sbean", canonical_sbean_sha256=lowered.canonical_sbean_sha256,
            lowered_ir_sha256=lowered.lowered_ir_sha256, case_id=lowered.case_id, parser_mode="sbean_v2_alg",
        )
    all_axioms = sorted({ax for axs in parsed_axioms.values() for ax in axs})
    assumptions = [
        f"Lean {EXPECTED_LEAN_VERSION} kernel and Lake toolchain trusted.",
        f"Clean-room Apache-2.0 contract ({entry['race_id']} v{entry['spec_version']}, checker {entry['checker_family']}).",
    ]
    if entry.get("scope_disclaimer"):
        assumptions.append(str(entry["scope_disclaimer"]))
    return _finalize_receipt({
        "receipt_version": RECEIPT_VERSION,
        "race_id": lowered.race_id,
        "spec_version": lowered.spec_version,
        "canonical_plan_sha256": lowered.lowered_ir_sha256,
        "accepted": ok,
        "cost": cost if ok else None,
        "theorem": master_thm,
        "lean_version": lean_version,
        "axioms": all_axioms,
        "assumptions": assumptions,
        "replay_command": "python3 -m checkers.replay --input <candidate.sbean>",
        "error": None if ok else (plan_err or "Plan rejected by Lean checker."),
        "rejection_category": None if ok else "mathematically_incorrect",
        "isolation_receipt": iso_dict,
        "signing_note": (
            "Unsigned local receipt digest only; production receipts require "
            "an external operator signing key outside workers."
        ),
        "source_kind": "sbean",
        "canonical_sbean_sha256": lowered.canonical_sbean_sha256,
        "lowered_ir_sha256": lowered.lowered_ir_sha256,
        "case_id": lowered.case_id,
        "parser_mode": "sbean_v2_alg",
    })


def verify_sbean_bytes(
    raw_bytes: bytes,
    timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    *,
    require_hard_isolation: bool | None = None,
    require_cgroup_limits: bool | None = None,
    isolation_policy: Any | None = None,
    contracts_path: pathlib.Path | None = None,
    open_races_path: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Validate, canonicalize, lower, and Lean 4.14.0-replay a Safe Bean v2 `.sbean` submission."""
    from checkers.bean import sbean as rtz_sbean

    doc = None
    canon_sbean_sha: str | None = None
    try:
        doc = rtz_sbean.parse_sbean(raw_bytes)
        if doc.header.kind == "opt":
            _, canon_opt_sha = rtz_sbean.canonicalize_sbean(doc)
            return _error_receipt(
                doc.header.race,
                doc.header.spec_version,
                None,
                "Optimiser profile (.sbean v2 #@kind opt) is NOT an algorithm record; use the RSI@home optimiser evaluator.",
                rejection_category="optimiser_profile_not_algorithm_record",
                source_kind="sbean",
                canonical_sbean_sha256=canon_opt_sha,
                case_id=doc.header.case,
                parser_mode="sbean_v2_opt",
                replay_command="python3 -m optimisers.verify --input <candidate.sbean>",
            )
        if doc.header.kind == "bound":
            gate = rtz_sbean.evaluate_bound_gate(doc)
            return _error_receipt(
                doc.header.race,
                doc.header.spec_version,
                None,
                gate["reason"],
                rejection_category=gate["rejection_category"],
                source_kind="sbean",
                canonical_sbean_sha256=gate["canonical_sbean_sha256"],
                case_id=doc.header.case,
                parser_mode="sbean_v2_bound",
                replay_command="python3 -m checkers.replay --input <candidate.sbean>",
            )
        val = rtz_sbean.validate_sbean(
            raw_bytes,
            contracts_path=contracts_path,
            open_races_path=open_races_path,
        )
        canon_sbean_sha = val.canonical_sbean_sha256 or val.sha256
        if doc.header.kind == "alg":
            lowered = rtz_sbean.lower_sbean_to_race_ir(doc, open_races_path=open_races_path)
            canon_sbean_sha = lowered.canonical_sbean_sha256
            if lowered.race_id not in SUPPORTED_RACES:
                return replay_open_race(
                    lowered,
                    timeout_seconds=timeout_seconds,
                    require_hard_isolation=require_hard_isolation,
                    require_cgroup_limits=require_cgroup_limits,
                    isolation_policy=isolation_policy,
                    open_races_path=open_races_path,
                )
            ir_bytes = _canonical_json(lowered.ir_dict).encode("utf-8")
            rec = verify_payload_bytes(
                ir_bytes,
                timeout_seconds=timeout_seconds,
                require_hard_isolation=require_hard_isolation,
                require_cgroup_limits=require_cgroup_limits,
                isolation_policy=isolation_policy,
            )
            rec.pop("receipt_sha256", None)
            rec["source_kind"] = "sbean"
            rec["canonical_sbean_sha256"] = lowered.canonical_sbean_sha256
            rec["lowered_ir_sha256"] = lowered.lowered_ir_sha256
            if lowered.canonical_network_sha256 is not None:
                rec["canonical_network_sha256"] = lowered.canonical_network_sha256
            if lowered.proof_strategy is not None:
                rec["proof_strategy"] = lowered.proof_strategy
            rec["case_id"] = lowered.case_id
            rec["parser_mode"] = "sbean_v2_alg"
            rec["replay_command"] = "python3 -m checkers.replay --input <candidate.sbean>"
            if rec.get("accepted") is True:
                rec["rejection_category"] = None
            elif not rec.get("rejection_category"):
                rec["rejection_category"] = "mathematically_incorrect"
            return _finalize_receipt(rec)

        # v1/v2 M03 #@kind bean support via replay CLI
        if doc.header.kind == "bean" and doc.header.race in ("M03", "demo-ternary"):
            from checkers import semantic as rtz_semantic

            prog, pmode, _ = rtz_semantic.extract_m03_program_from_sbean(raw_bytes)
            ir_env = {
                "race_id": "demo-ternary",
                "spec_version": 1,
                "parent_id": None if doc.header.parent in (None, "baseline") else doc.header.parent,
                "plan": prog,
            }
            ir_bytes = _canonical_json(ir_env).encode("utf-8")
            lowered_sha = _sha256_hex(_canonical_json({
                "race_id": "demo-ternary",
                "spec_version": 1,
                "plan": prog,
            }))
            rec = verify_payload_bytes(
                ir_bytes,
                timeout_seconds=timeout_seconds,
                require_hard_isolation=require_hard_isolation,
                require_cgroup_limits=require_cgroup_limits,
                isolation_policy=isolation_policy,
            )
            rec.pop("receipt_sha256", None)
            rec["source_kind"] = "sbean"
            rec["canonical_sbean_sha256"] = canon_sbean_sha
            rec["lowered_ir_sha256"] = lowered_sha
            rec["case_id"] = doc.header.case
            rec["parser_mode"] = pmode
            rec["replay_command"] = "python3 -m checkers.replay --input <candidate.sbean>"
            return _finalize_receipt(rec)

        return _error_receipt(
            doc.header.race,
            doc.header.spec_version,
            None,
            f"No Lean replay lowerer implemented for race={doc.header.race!r} kind={doc.header.kind!r}.",
            rejection_category="unsupported_proof_strategy",
            source_kind="sbean",
            canonical_sbean_sha256=canon_sbean_sha,
            case_id=doc.header.case,
            parser_mode=f"sbean_v{doc.header.version}_{doc.header.kind}",
            replay_command="python3 -m checkers.replay --input <candidate.sbean>",
        )
    except rtz_sbean.SBeanError as exc:
        if doc is not None and canon_sbean_sha is None:
            try:
                _, canon_sbean_sha = rtz_sbean.canonicalize_sbean(doc)
            except Exception:
                canon_sbean_sha = doc.sha256
        return _error_receipt(
            doc.header.race if doc is not None else None,
            doc.header.spec_version if doc is not None else None,
            None,
            str(exc),
            rejection_category=exc.rejection_category,
            source_kind="sbean",
            canonical_sbean_sha256=canon_sbean_sha,
            case_id=doc.header.case if doc is not None else None,
            parser_mode=f"sbean_v{doc.header.version}_{doc.header.kind}" if doc is not None else "sbean_parse",
            replay_command="python3 -m checkers.replay --input <candidate.sbean>",
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay a bounded Race to Zero Safe Bean (.sbean) or internal JSON plan in the Lean 4 kernel."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--input", type=pathlib.Path, help="Path to .sbean candidate (or internal JSON plan) file.")
    group.add_argument("--stdin", action="store_true", help="Read .sbean candidate (or internal JSON plan) from stdin.")
    parser.add_argument(
        "--isolated",
        action="store_true",
        help="Run Lean 4 replay inside disposable bubblewrap sandbox (fail closed if unavailable).",
    )
    parser.add_argument(
        "--production-isolation",
        action="store_true",
        help="Require both bwrap namespace isolation and systemd-run cgroups v2 limits (fail closed).",
    )
    args = parser.parse_args(argv)

    if args.stdin:
        from checkers.bean import sbean as rtz_sbean

        raw = sys.stdin.buffer.read(rtz_sbean.MAX_SBEAN_V2_BYTES + 1)
        is_sbean = raw.lstrip().startswith(b"#@sbean")
    else:
        from checkers.bean import sbean as rtz_sbean

        with args.input.open("rb") as fh:
            raw = fh.read(rtz_sbean.MAX_SBEAN_V2_BYTES + 1)
        is_sbean = args.input.suffix.lower() == ".sbean" or raw.lstrip().startswith(b"#@sbean")

    verify_fn = verify_sbean_bytes if is_sbean else verify_payload_bytes
    if args.production_isolation:
        from security.sandbox import production_isolation_policy

        receipt = verify_fn(
            raw,
            isolation_policy=production_isolation_policy(),
        )
    else:
        req_iso: bool | None = True if args.isolated else None
        receipt = verify_fn(
            raw,
            require_hard_isolation=req_iso,
        )
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0 if receipt["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
