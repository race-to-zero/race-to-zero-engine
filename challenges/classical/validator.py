# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict validator and catalogue search for classical backlog and family aliases.

All 42 classical proposals live strictly separate from the frozen 144-family
challenges/registry/problems.json registry and start in draft with
official_race_id=None, record_enabled=False, and dispatch_enabled=False.
"""

from __future__ import annotations

import argparse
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

CLASSICAL_DIR = Path(__file__).resolve().parent
DEFAULT_BACKLOG_PATH = CLASSICAL_DIR / "backlog.json"
DEFAULT_ALIASES_PATH = CLASSICAL_DIR.parent / "registry" / "aliases.json"
BACKLOG_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "classical-backlog.schema.json"
ALIASES_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "family-aliases.schema.json"

EXPECTED_PROPOSAL_COUNT = 42
EXPECTED_AREA_COUNT = 7
EXPECTED_PILOT_IDS: frozenset[str] = frozenset({"CL-01", "CL-07", "CL-13", "CL-19"})
EXPECTED_RESEARCH_QUEUE_IDS: frozenset[str] = frozenset({"CL-10"})
REQUIRED_ALIAS_FAMILIES: frozenset[str] = frozenset(
    {"G01", "G02", "G08", "K03", "K05", "N05", "H04", "K04", "A01", "M01", "M02", "M03", "N03"}
)


def load_backlog(path: Path | str = DEFAULT_BACKLOG_PATH) -> dict[str, Any]:
    data = load_json_strict(path)
    if not isinstance(data, dict):
        raise ValidationError("classical backlog root must be a JSON object")
    return data


def load_aliases(path: Path | str = DEFAULT_ALIASES_PATH) -> dict[str, Any]:
    data = load_json_strict(path)
    if not isinstance(data, dict):
        raise ValidationError("family aliases root must be a JSON object")
    return data


def validate_backlog(
    backlog: dict[str, Any] | None = None,
    *,
    backlog_path: Path | str = DEFAULT_BACKLOG_PATH,
    registry: dict[str, Any] | None = None,
) -> dict[str, Any]:
    doc = load_backlog(backlog_path) if backlog is None else backlog
    schema = load_json_strict(BACKLOG_SCHEMA_PATH)
    validate_against_schema(doc, schema)

    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    valid_family_ids = {f["id"] for f in reg["families"]}

    proposals = doc["proposals"]
    areas = doc["areas"]
    if len(proposals) != EXPECTED_PROPOSAL_COUNT:
        raise ValidationError(f"Expected {EXPECTED_PROPOSAL_COUNT} proposals, got {len(proposals)}")
    if len(areas) != EXPECTED_AREA_COUNT:
        raise ValidationError(f"Expected {EXPECTED_AREA_COUNT} areas, got {len(areas)}")

    expected_ids = {f"CL-{i:02d}" for i in range(1, EXPECTED_PROPOSAL_COUNT + 1)}
    seen_ids: set[str] = set()
    area_map: dict[str, str] = {}
    area_membership: dict[str, set[str]] = {}
    for area in areas:
        aid = area["area_id"]
        if aid in area_map:
            raise ValidationError(f"Duplicate area_id: {aid!r}")
        area_map[aid] = area["name"]
        area_membership[aid] = set(area["proposal_ids"])

    actual_pilots: set[str] = set()
    actual_research: set[str] = set()
    all_area_refs: set[str] = set()
    for members in area_membership.values():
        if all_area_refs & members:
            raise ValidationError(f"Proposal appears in multiple areas: {sorted(all_area_refs & members)}")
        all_area_refs |= members
    if all_area_refs != expected_ids:
        raise ValidationError(f"Area proposal_ids mismatch: missing={sorted(expected_ids - all_area_refs)}, extra={sorted(all_area_refs - expected_ids)}")

    for prop in proposals:
        pid = prop["id"]
        if pid in seen_ids:
            raise ValidationError(f"Duplicate proposal id: {pid!r}")
        seen_ids.add(pid)
        if prop["publication"] != "draft":
            raise ValidationError(f"{pid}: publication must be 'draft'")
        if prop["official_race_id"] is not None:
            raise ValidationError(f"{pid}: official_race_id must be null")
        if prop["record_enabled"] is not False or prop["dispatch_enabled"] is not False:
            raise ValidationError(f"{pid}: record_enabled and dispatch_enabled must be false")
        if prop["area_id"] not in area_map or prop["area"] != area_map[prop["area_id"]]:
            raise ValidationError(f"{pid}: area mismatch for {prop['area_id']!r}")
        if pid not in area_membership[prop["area_id"]]:
            raise ValidationError(f"{pid}: missing from area {prop['area_id']} proposal_ids")
        for ov in prop["overlaps_existing_families"]:
            if ov["family_id"] not in valid_family_ids:
                raise ValidationError(f"{pid}: unknown overlapping family_id {ov['family_id']!r}")
        if prop["pilot"]:
            actual_pilots.add(pid)
            if prop["pilot_package_path"] != f"challenges/classical/pilots/{pid}":
                raise ValidationError(f"{pid}: invalid pilot_package_path {prop['pilot_package_path']!r}")
            if prop["status"] != "pilot_draft":
                raise ValidationError(f"{pid}: pilot proposal status must be 'pilot_draft'")
        else:
            if prop["pilot_package_path"] is not None:
                raise ValidationError(f"{pid}: non-pilot proposal must have pilot_package_path=null")
        if prop["research_queue"]:
            actual_research.add(pid)

    if seen_ids != expected_ids:
        raise ValidationError(f"Proposal IDs mismatch: missing={sorted(expected_ids - seen_ids)}, extra={sorted(seen_ids - expected_ids)}")
    if actual_pilots != EXPECTED_PILOT_IDS or set(doc["pilot_ids"]) != EXPECTED_PILOT_IDS:
        raise ValidationError(f"Pilot IDs must be {sorted(EXPECTED_PILOT_IDS)}, got {sorted(actual_pilots)}")
    if actual_research != EXPECTED_RESEARCH_QUEUE_IDS or set(doc["research_queue_ids"]) != EXPECTED_RESEARCH_QUEUE_IDS:
        raise ValidationError(f"Research queue IDs must be {sorted(EXPECTED_RESEARCH_QUEUE_IDS)}, got {sorted(actual_research)}")

    cl10 = next(p for p in proposals if p["id"] == "CL-10")
    if cl10["status"] != "pending_objective_agreement" or cl10["evaluation_track"] != "quality_at_fixed_budget":
        raise ValidationError("CL-10 E-Means must be pending_objective_agreement on quality_at_fixed_budget track")

    return {
        "proposal_count": len(proposals),
        "area_count": len(areas),
        "pilot_ids": sorted(actual_pilots),
        "research_queue_ids": sorted(actual_research),
    }


def validate_aliases(
    aliases_doc: dict[str, Any] | None = None,
    *,
    aliases_path: Path | str = DEFAULT_ALIASES_PATH,
    registry: dict[str, Any] | None = None,
    backlog: dict[str, Any] | None = None,
) -> dict[str, Any]:
    doc = load_aliases(aliases_path) if aliases_doc is None else aliases_doc
    schema = load_json_strict(ALIASES_SCHEMA_PATH)
    validate_against_schema(doc, schema)

    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    bl = load_backlog() if backlog is None else backlog
    valid_fam_ids = {f["id"] for f in reg["families"]}
    valid_cl_ids = {p["id"] for p in bl["proposals"]}

    aliases = doc["aliases"]
    missing_req = REQUIRED_ALIAS_FAMILIES - set(aliases.keys())
    if missing_req:
        raise ValidationError(f"Missing required family aliases: {sorted(missing_req)}")

    for fid, entry in aliases.items():
        if fid not in valid_fam_ids:
            raise ValidationError(f"Alias references unknown family_id {fid!r}")
        if entry["scope_label"] == "partial" and not entry["partial_note"]:
            raise ValidationError(f"Alias {fid} has scope_label='partial' but no partial_note")
        for cid in entry["related_classical_ids"]:
            if cid not in valid_cl_ids:
                raise ValidationError(f"Alias {fid} references unknown classical ID {cid!r}")

    return {"alias_count": len(aliases), "partial_count": sum(1 for e in aliases.values() if e["scope_label"] == "partial")}


def search_catalogue(
    query: str,
    *,
    registry: dict[str, Any] | None = None,
    aliases_doc: dict[str, Any] | None = None,
    backlog: dict[str, Any] | None = None,
) -> dict[str, list[dict[str, Any]]]:
    """Search existing 144 families and 42 classical proposals distinctly."""
    q = query.strip().lower()
    if not q:
        return {"existing_families": [], "classical_proposals": []}

    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    ali = (load_aliases() if aliases_doc is None else aliases_doc)["aliases"]
    bl = load_backlog() if backlog is None else backlog

    existing_hits: list[dict[str, Any]] = []
    for fam in reg["families"]:
        fid = fam["id"]
        a_entry = ali.get(fid)
        haystack_parts = [fid.lower(), fam["title"].lower(), fam["family"].lower(), fam["task"].lower()]
        if a_entry:
            haystack_parts.extend(x.lower() for x in a_entry["display_aliases"])
            haystack_parts.extend(x.lower() for x in a_entry["search_tokens"])
        if any(q in part for part in haystack_parts):
            existing_hits.append(
                {
                    "id": fid,
                    "title": fam["title"],
                    "scope_label": a_entry["scope_label"] if a_entry else "full",
                    "display_aliases": a_entry["display_aliases"] if a_entry else [],
                    "partial_note": a_entry["partial_note"] if a_entry else None,
                    "publication": fam["publication"],
                }
            )

    classical_hits: list[dict[str, Any]] = []
    for prop in bl["proposals"]:
        haystack_parts = [
            prop["id"].lower(),
            prop["title"].lower(),
            prop["area"].lower(),
            *(x.lower() for x in prop["starting_methods"]),
            *(x.lower() for x in prop["search_aliases"]),
        ]
        if any(q in part for part in haystack_parts):
            classical_hits.append(
                {
                    "id": prop["id"],
                    "title": prop["title"],
                    "area": prop["area"],
                    "starting_methods": prop["starting_methods"],
                    "status": prop["status"],
                    "publication": prop["publication"],
                }
            )

    return {
        "existing_families": existing_hits,
        "classical_proposals": classical_hits,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate classical algorithm draft backlog and family search aliases."
    )
    parser.parse_args(argv)
    try:
        reg = load_registry(DEFAULT_PROBLEMS_PATH)
        bl = load_backlog()
        ali = load_aliases()
        bl_summary = validate_backlog(bl, registry=reg)
        ali_summary = validate_aliases(ali, registry=reg, backlog=bl)
        print(
            f"CLASSICAL VALIDATION: PASS "
            f"(proposals={bl_summary['proposal_count']}, areas={bl_summary['area_count']}, "
            f"pilots={bl_summary['pilot_ids']}, research_queue={bl_summary['research_queue_ids']}, "
            f"aliases={ali_summary['alias_count']}, partial_aliases={ali_summary['partial_count']})"
        )
        return 0
    except ValidationError as exc:
        print(f"CLASSICAL VALIDATION: FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
