# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Authoritative 144-family Race to Zero contracts loader API."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

DEFAULT_CONTRACTS_PATH = Path(__file__).resolve().parent / "races.json"
DEFAULT_OPEN_RACES_PATH = Path(__file__).resolve().parent.parent / "open_races.json"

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
    """Look up a single race, tutorial, or open classical contract by exact ID.

    Checks ``races`` first, then ``tutorials``, then open classical entries in
    ``challenges/open_races.json``. Raises KeyError if unknown.
    """
    data = load_race_contracts(path)
    races = data.get("races", {})
    if race_id in races:
        return races[race_id]
    tutorials = data.get("tutorials", {})
    if race_id in tutorials:
        return tutorials[race_id]
    if DEFAULT_OPEN_RACES_PATH.is_file():
        open_doc = json.loads(DEFAULT_OPEN_RACES_PATH.read_text(encoding="utf-8"))
        if isinstance(open_doc, dict) and open_doc.get("schema_version") == "rtz-open-races-v1":
            for entry in open_doc.get("races", ()):
                if (
                    isinstance(entry, dict)
                    and entry.get("race_id") == race_id
                    and entry.get("source") in ("classical", "ml_frontier")
                    and entry.get("activation_status") == "open"
                ):
                    return {
                        "race_id": race_id,
                        "spec_version": int(entry.get("spec_version", 1)),
                        "activation_status": "open",
                        "domain": str(entry.get("domain", "general")),
                        "family": str(entry.get("family", "Classical algorithms")),
                        "title": str(entry.get("title", race_id)),
                        "phase": "pilot",
                        "accepted_kinds": list(entry.get("accepted_kinds", ["alg"])),
                        "accepted_kinds_rationale": (
                            f"Open clean-room {entry.get('source')} race {race_id} accepting native Safe Bean v2 (#@kind alg)."
                        ),
                        "requires_backward": False,
                        "backward_rationale": "Exact classical witness race; no backward gradients.",
                        "required_inputs": [f"Frozen clean-room cases in {entry.get('package_path', '')}/cases.json"],
                        "required_outputs": [str(entry.get("work_unit", "Verified witness"))],
                        "required_gradients": [],
                        "numerical_contract": {
                            "model": "exact_discrete_witness",
                            "exact_arithmetic": True,
                            "error_bound": "0 (exact Lean 4.14.0 witness verification)",
                            "notes": "Clean-room Apache-2.0 classical backlog pilot.",
                        },
                        "resource_limits": {
                            **DEFAULT_RESOURCE_LIMITS,
                            "max_sbean_bytes": 65536,
                            "max_sbean_lines": 1200,
                            "max_ast_nodes": 8192,
                        },
                        "cost_metric": {
                            "unit": str(entry.get("work_unit", "Witness cost")),
                            "direction": str(entry.get("direction", "minimize")),
                            "timing_only": False,
                            "description": f"Exact verified cost in {entry.get('lean_module', '')}.",
                        },
                        "verification_requirements": {
                            "dimensions": list(VERIFICATION_DIMENSIONS),
                            "applicable_dimensions": [
                                "format_and_syntax",
                                "structural_safety",
                                "resource_boundedness",
                                "mathematical_correctness",
                                "computational_cost_correctness",
                            ],
                            "semantic_verifier_status": "implemented",
                            "lean_checker_module": entry.get("lean_module"),
                            "unproved_obligations": [
                                "Hardware wall-clock timing is excluded from discrete exact witness cost."
                            ],
                        },
                        "benchmark_requirements": {
                            "required_for_record": False,
                            "required_for_reproduced_gain": True,
                            "timing_only": False,
                            "protocol": "paired-v1",
                            "requires_fresh_confirmation": True,
                            "requires_independent_replication": True,
                        },
                    }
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
