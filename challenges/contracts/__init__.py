# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Authoritative 144-family Race to Zero contracts loader API."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

DEFAULT_CONTRACTS_PATH = Path(__file__).resolve().parent / "races.json"

VERIFICATION_DIMENSIONS: tuple[str, ...] = (
    "format_and_syntax",
    "structural_safety",
    "resource_boundedness",
    "mathematical_correctness",
    "gradient_correctness",
    "numerical_correctness",
    "computational_cost_correctness",
    "compiler_and_lowering_correctness",
    "empirical_performance",
    "independent_reproduction",
)

DEFAULT_RESOURCE_LIMITS: dict[str, int] = {
    "max_sbean_bytes": 32768,
    "max_sbean_lines": 400,
    "max_nesting_depth": 16,
    "max_ast_nodes": 2048,
    "max_capsule_stages": 16,
    "max_expanded_ops": 1000000,
    "max_tensor_elements": 67108864,
    "max_intermediate_bytes": 268435456,
    "max_loop_trip_count": 65536,
    "max_emitted_code_bytes": 262144,
    "max_exec_seconds": 30,
}


def load_race_contracts(path: Path | None = None) -> dict[str, Any]:
    """Load the authoritative rtz-race-contracts-v1 JSON document."""
    target = DEFAULT_CONTRACTS_PATH if path is None else Path(path)
    raw = target.read_text(encoding="utf-8")
    data = json.loads(raw)
    if not isinstance(data, dict) or data.get("schema_version") != "rtz-race-contracts-v1":
        raise ValueError(f"Invalid race contracts document at {target}")
    return data


def get_race_contract(race_id: str, path: Path | None = None) -> dict[str, Any]:
    """Look up a single race or tutorial contract by exact ID.

    Checks ``races`` first, then ``tutorials``. Raises KeyError if unknown.
    """
    data = load_race_contracts(path)
    races = data.get("races", {})
    if race_id in races:
        return races[race_id]
    tutorials = data.get("tutorials", {})
    if race_id in tutorials:
        return tutorials[race_id]
    raise KeyError(f"Unknown race or tutorial contract ID: {race_id!r}")


def training_races_requiring_backward(path: Path | None = None) -> frozenset[str]:
    """Return the frozenset of catalogue race IDs with requires_backward == True."""
    data = load_race_contracts(path)
    races = data.get("races", {})
    return frozenset(
        race_id
        for race_id, contract in races.items()
        if contract.get("requires_backward") is True
    )


__all__ = [
    "DEFAULT_CONTRACTS_PATH",
    "DEFAULT_RESOURCE_LIMITS",
    "VERIFICATION_DIMENSIONS",
    "get_race_contract",
    "load_race_contracts",
    "training_races_requiring_backward",
]
