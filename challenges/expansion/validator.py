# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict validator for proposal_map.json (120 IDs / 113 canonical) and coverage_audit.json."""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import sys
from typing import Any

from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    load_registry,
    validate_against_schema,
)

EXPANSION_DIR = Path(__file__).resolve().parent
DEFAULT_PROPOSAL_MAP_PATH = EXPANSION_DIR / "proposal_map.json"
DEFAULT_COVERAGE_AUDIT_PATH = EXPANSION_DIR / "coverage_audit.json"
PROPOSAL_MAP_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "proposal-map.schema.json"
COVERAGE_AUDIT_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "coverage-audit.schema.json"

EXPECTED_TOTAL_PROPOSAL_IDS = 120
EXPECTED_UNIQUE_CANONICAL_COUNT = 113
EXPECTED_DUPLICATE_COUNT = 7
EXPECTED_DEDUP_MAP: dict[str, str] = {
    "ML15": "CL07",
    "ML16": "CL08",
    "ML17": "CL09",
    "ML18": "CL10",
    "ML19": "CL11",
    "ML20": "CL12",
    "ML21": "CL35",
}


def load_proposal_map(path: Path | str = DEFAULT_PROPOSAL_MAP_PATH) -> dict[str, Any]:
    data = load_json_strict(path)
    if not isinstance(data, dict):
        raise ValidationError("proposal_map root must be a JSON object")
    return data


def load_coverage_audit(path: Path | str = DEFAULT_COVERAGE_AUDIT_PATH) -> dict[str, Any]:
    data = load_json_strict(path)
    if not isinstance(data, dict):
        raise ValidationError("coverage_audit root must be a JSON object")
    return data


def validate_proposal_map(
    doc: dict[str, Any] | None = None,
    *,
    path: Path | str = DEFAULT_PROPOSAL_MAP_PATH,
    registry: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Validate proposal_map.json strictly against schema, uniqueness, and draft invariants."""
    data = load_proposal_map(path) if doc is None else doc
    schema = load_json_strict(PROPOSAL_MAP_SCHEMA_PATH)
    validate_against_schema(data, schema)

    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    valid_existing = {f["id"] for f in reg["families"]}

    proposals = data["proposals"]
    seen_ids: set[str] = set()
    by_id: dict[str, dict[str, Any]] = {}
    for p in proposals:
        pid = p["proposal_id"]
        if pid in seen_ids:
            raise ValidationError(f"Duplicate proposal_id: {pid!r}")
        seen_ids.add(pid)
        by_id[pid] = p

    if len(proposals) != data["total_proposal_ids"]:
        raise ValidationError(
            f"total_proposal_ids mismatch: declared {data['total_proposal_ids']} vs actual {len(proposals)}"
        )

    dups = {p["proposal_id"]: p["duplicate_of"] for p in proposals if p["duplicate_of"] is not None}
    unique_count = len(proposals) - len(dups)
    if unique_count != data["unique_canonical_count"]:
        raise ValidationError(
            f"unique_canonical_count mismatch: declared {data['unique_canonical_count']} vs actual {unique_count}"
        )
    if len(dups) != data["duplicate_count"]:
        raise ValidationError(
            f"duplicate_count mismatch: declared {data['duplicate_count']} vs actual {len(dups)}"
        )

    for dup_id, canon_id in dups.items():
        if canon_id not in by_id:
            raise ValidationError(f"{dup_id}: duplicate_of target {canon_id!r} does not exist")
        if by_id[canon_id]["duplicate_of"] is not None:
            raise ValidationError(f"{dup_id}: duplicate_of chain to {canon_id!r} is forbidden")

    # Enforce strict draft/closed invariants & valid existing IDs
    for p in proposals:
        pid = p["proposal_id"]
        if p["publication"] != "draft":
            raise ValidationError(f"{pid}: publication must remain 'draft'")
        if p["record_enabled"] is not False or p["dispatch_enabled"] is not False:
            raise ValidationError(f"{pid}: record_enabled and dispatch_enabled must be false")
        for eid in p["related_existing_ids"]:
            if eid not in valid_existing:
                raise ValidationError(f"{pid}: unknown related_existing_id {eid!r}")

    # Verify summary count tables match entries (canonical-only counts for unique tallies? No, all entries!)
    canonical = [p for p in proposals if p["duplicate_of"] is None]
    expected_counts = {
        "by_source_list": dict(sorted(Counter(p["source_list"] for p in canonical).items())),
        "by_domain": dict(sorted(Counter(p["domain"] for p in canonical).items())),
        "by_area": dict(sorted(Counter(p["area"] for p in canonical).items())),
        "by_priority": dict(sorted(Counter(p["priority"] for p in canonical).items())),
        "by_disposition": dict(sorted(Counter(p["disposition"] for p in canonical).items())),
        "by_evaluation_track": dict(sorted(Counter(p["evaluation_track"] for p in canonical).items())),
        "by_maturity_level": dict(sorted(Counter(str(p["maturity_level"]) for p in canonical).items())),
    }
    for key, exp in expected_counts.items():
        if data["counts"][key] != exp:
            raise ValidationError(
                f"counts.{key} mismatch: declared {data['counts'][key]} vs actual {exp}"
            )

    return {
        "total_proposal_ids": len(proposals),
        "unique_canonical_count": unique_count,
        "duplicate_count": len(dups),
        "pilot_count": len(data["pilot_canonical_ids"]),
    }


def validate_coverage_audit(
    doc: dict[str, Any] | None = None,
    *,
    path: Path | str = DEFAULT_COVERAGE_AUDIT_PATH,
) -> dict[str, Any]:
    data = load_coverage_audit(path) if doc is None else doc
    schema = load_json_strict(COVERAGE_AUDIT_SCHEMA_PATH)
    validate_against_schema(data, schema)
    total_orient = sum(a["orientation_count"] for a in data["orientation_gaps"]["areas"])
    if total_orient != 360:
        raise ValidationError(f"orientation_gaps sum must equal 360, got {total_orient}")
    return {
        "model_family_count": len(data["model_family_matrix"]),
        "external_reference_count": len(data["external_references"]),
        "orientation_total": total_orient,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate unified 120-proposal expansion map and coverage audit."
    )
    parser.parse_args(argv)
    try:
        pm_sum = validate_proposal_map()
        ca_sum = validate_coverage_audit()
        print(
            f"EXPANSION VALIDATION: PASS "
            f"(proposal_ids={pm_sum['total_proposal_ids']}, "
            f"unique_canonical={pm_sum['unique_canonical_count']}, "
            f"duplicates={pm_sum['duplicate_count']}, "
            f"pilots={pm_sum['pilot_count']}, "
            f"model_families={ca_sum['model_family_count']}, "
            f"external_refs={ca_sum['external_reference_count']}, "
            f"orientation_total={ca_sum['orientation_total']})"
        )
        return 0
    except ValidationError as exc:
        print(f"EXPANSION VALIDATION: FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
