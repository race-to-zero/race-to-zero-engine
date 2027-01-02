# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict validator for licence_provenance.json (rtz-licence-provenance-v1).

CLI:
    python3 -m challenges.provenance.validator
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any, Mapping

from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    load_registry,
    validate_against_schema,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_PROVENANCE_PATH = Path(__file__).resolve().parent / "licence_provenance.json"
DEFAULT_PROVENANCE_SCHEMA = DEFAULT_SCHEMAS_DIR / "licence-provenance.schema.json"
DEFAULT_PROPOSAL_MAP_PATH = REPO_ROOT / "challenges" / "expansion" / "proposal_map.json"
DEFAULT_CLASSICAL_BACKLOG_PATH = REPO_ROOT / "challenges" / "classical" / "backlog.json"


def load_provenance(path: Path | str = DEFAULT_PROVENANCE_PATH) -> dict[str, Any]:
    data = load_json_strict(path)
    if not isinstance(data, dict):
        raise ValidationError("licence_provenance root must be a JSON object")
    return data


def get_cleared_clean_room_specs(
    provenance: Mapping[str, Any] | None = None,
) -> dict[tuple[str, int], Mapping[str, Any]]:
    """Return mapping ``(race_id, spec_version) -> entry`` for explicit clean-room Apache-2.0 specs."""
    prov = load_provenance() if provenance is None else provenance
    out: dict[tuple[str, int], Mapping[str, Any]] = {}
    for entry in prov.get("clean_room_self_contained_specs", ()):
        if not isinstance(entry, Mapping):
            continue
        if (
            entry.get("production_clearance") == "cleared_clean_room_apache2"
            and entry.get("licence") == "Apache-2.0"
            and entry.get("code_imported") is False
            and entry.get("test_data_imported") is False
            and entry.get("gm_reciprocity_hold") is False
            and isinstance(entry.get("race_id"), str)
            and isinstance(entry.get("spec_version"), int)
            and not isinstance(entry.get("spec_version"), bool)
        ):
            out[(entry["race_id"], entry["spec_version"])] = entry
    return out


def assert_no_uncleared_sources_in_production(
    provenance: Mapping[str, Any] | None = None,
    *,
    registry: Mapping[str, Any] | None = None,
    open_race_versions: Mapping[str, int] | None = None,
) -> None:
    """Fail closed if any open/production-activated family references an uncleared source (e.g. `gm`).

    An explicit ``clean_room_self_contained_specs`` entry with
    ``production_clearance="cleared_clean_room_apache2"`` may clear a self-contained
    versioned spec ONLY when the family has zero ``excluded_pending_legal_review``
    holds (such as ``gm``) and the exact ``(race_id, spec_version)`` matches.
    """
    prov = load_provenance() if provenance is None else provenance
    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    refs = prov.get("registry_references", {})
    if not isinstance(refs, Mapping):
        raise ValidationError("provenance registry_references must be a mapping")
    clean_room = get_cleared_clean_room_specs(prov)

    violations: list[str] = []
    for fam in reg.get("families", []):
        if not isinstance(fam, Mapping):
            continue
        is_prod = (
            fam.get("publication") != "draft"
            or fam.get("record_enabled") is True
            or fam.get("dispatch_enabled") is True
        )
        if not is_prod:
            continue
        fid = str(fam.get("id"))
        has_excluded_hold = False
        ref_violations: list[str] = []
        for rid in fam.get("reference_ids", []):
            entry = refs.get(rid)
            if not isinstance(entry, Mapping):
                ref_violations.append(f"{fid}: missing provenance audit for reference {rid!r}")
                continue
            clearance = entry.get("production_clearance")
            if clearance == "excluded_pending_legal_review":
                has_excluded_hold = True
            if clearance != "cleared":
                ref_violations.append(
                    f"{fid}: active/non-draft family cites uncleared source {rid!r} "
                    f"(production_clearance={clearance!r})"
                )
        if ref_violations:
            spec_ver = open_race_versions.get(fid) if isinstance(open_race_versions, Mapping) else None
            if (
                not has_excluded_hold
                and isinstance(spec_ver, int)
                and not isinstance(spec_ver, bool)
                and (fid, spec_ver) in clean_room
            ):
                continue
            violations.extend(ref_violations)

    # Also enforce fail-closed clean-room clearance for any open classical CLxx races
    if isinstance(open_race_versions, Mapping):
        primary_ids = {
            str(fam.get("id"))
            for fam in reg.get("families", [])
            if isinstance(fam, Mapping) and fam.get("id") is not None
        }
        for rid, spec_ver in sorted(open_race_versions.items()):
            if rid in primary_ids:
                continue
            if (
                not isinstance(spec_ver, int)
                or isinstance(spec_ver, bool)
                or (rid, spec_ver) not in clean_room
            ):
                violations.append(
                    f"{rid}: open non-primary race v{spec_ver} lacks a cleared_clean_room_apache2 entry"
                )
    if violations:
        raise ValidationError(
            "Uncleared provenance sources blocked from production: " + "; ".join(violations)
        )


def validate_provenance(
    doc: dict[str, Any] | None = None,
    *,
    path: Path | str = DEFAULT_PROVENANCE_PATH,
    registry: dict[str, Any] | None = None,
    proposal_map: dict[str, Any] | None = None,
    classical_backlog: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Validate licence_provenance.json against schema, problems.json, and production locks."""
    data = load_provenance(path) if doc is None else doc
    schema = load_json_strict(DEFAULT_PROVENANCE_SCHEMA)
    validate_against_schema(data, schema)

    reg = load_registry(DEFAULT_PROBLEMS_PATH) if registry is None else registry
    pm = (
        load_json_strict(DEFAULT_PROPOSAL_MAP_PATH)
        if proposal_map is None
        else proposal_map
    )
    cb = (
        load_json_strict(DEFAULT_CLASSICAL_BACKLOG_PATH)
        if classical_backlog is None
        else classical_backlog
    )

    expected_refs = set(reg["references"].keys())
    actual_refs = set(data["registry_references"].keys())
    if actual_refs != expected_refs:
        missing = sorted(expected_refs - actual_refs)
        extra = sorted(actual_refs - expected_refs)
        raise ValidationError(
            f"registry_references mismatch: missing={missing}, extra={extra}"
        )

    # Recompute exact family citations from problems.json
    cites: dict[str, list[str]] = {rid: [] for rid in expected_refs}
    for fam in reg["families"]:
        fid = fam["id"]
        for rid in fam.get("reference_ids", []):
            cites[rid].append(fid)

    code_imported_count = 0
    test_data_imported_count = 0
    for rid, entry in sorted(data["registry_references"].items()):
        if entry["id"] != rid:
            raise ValidationError(f"Reference key {rid!r} != entry.id {entry['id']!r}")
        if entry["url"] != reg["references"][rid]["url"]:
            raise ValidationError(
                f"Reference {rid!r} URL mismatch: {entry['url']!r} != {reg['references'][rid]['url']!r}"
            )
        expected_cited = sorted(cites[rid])
        if sorted(entry["cited_by_families"]) != expected_cited:
            raise ValidationError(
                f"Reference {rid!r} cited_by_families mismatch: "
                f"{entry['cited_by_families']} != {expected_cited}"
            )
        if entry["code_imported"]:
            code_imported_count += 1
        if entry["test_data_imported"]:
            test_data_imported_count += 1

    # Explicit gm safety audit checks
    gm = data["registry_references"]["gm"]
    if gm["production_clearance"] != "excluded_pending_legal_review":
        raise ValidationError("gm must stay excluded_pending_legal_review")
    if gm["rewrite_does_not_clear_licence"] is not True:
        raise ValidationError("gm must set rewrite_does_not_clear_licence=true")
    if gm["requires_qualified_human_legal_review"] is not True:
        raise ValidationError("gm must set requires_qualified_human_legal_review=true")
    if gm["code_imported"] is not False or gm["test_data_imported"] is not False:
        raise ValidationError("gm code/test data must remain unimported")

    # Reject any clean-room exemption on a family carrying an excluded legal hold (e.g. gm),
    # while allowing registered non-research-queue classical backlog IDs (CL[0-9]{2}).
    fam_by_id = {f["id"]: f for f in reg["families"]}
    classical_by_id = {
        p["id"].replace("-", ""): p
        for p in cb.get("proposals", [])
        if isinstance(p, Mapping) and isinstance(p.get("id"), str)
    }
    seen_cr: set[tuple[str, int]] = set()
    ml_frontier_open_ids: set[str] = set()
    ml_roadmap_path = DEFAULT_PROBLEMS_PATH.parent.parent / "ml_frontier" / "roadmap.json"
    if ml_roadmap_path.is_file():
        ml_doc = load_json_strict(ml_roadmap_path)
        ml_frontier_open_ids = {
            str(f["ml_id"])
            for f in ml_doc.get("families", [])
            if isinstance(f, Mapping) and f.get("status") == "open"
        }
    ml_gen2_backlog_path = DEFAULT_PROBLEMS_PATH.parent.parent / "ml_frontier_gen2_backlog.json"
    if ml_gen2_backlog_path.is_file():
        ml_gen2_doc = load_json_strict(ml_gen2_backlog_path)
        ml_frontier_open_ids |= {
            str(f["id"])
            for f in ml_gen2_doc.get("families", [])
            if isinstance(f, Mapping) and str(f.get("status") or "").startswith("open")
        }
    ml_gen3_portfolio_path = DEFAULT_PROBLEMS_PATH.parent.parent / "ml_frontier_gen3_portfolio.json"
    if ml_gen3_portfolio_path.is_file():
        ml_gen3_doc = load_json_strict(ml_gen3_portfolio_path)
        ml_frontier_open_ids |= {
            str(f["id"])
            for f in ml_gen3_doc.get("families", [])
            if isinstance(f, Mapping) and str(f.get("status") or "").startswith("open")
        }
    for _wave_fname in (
        "frontier_expansion_wave_entries.json",
        "v2_stream1_kernels_entries.json",
        "v2_stream2_distributed_entries.json",
        "v2_stream3_numerics_entries.json",
        "v2_stream4_data_serving_entries.json",
        "staged_antisat_stream_a.json",
        "staged_antisat_stream_b.json",
        "staged_antisat_stream_c.json",
        "staged_antisat_stream_d.json",
    ):
        frontier_wave_path = DEFAULT_PROBLEMS_PATH.parent.parent / _wave_fname
        if frontier_wave_path.is_file():
            fw_doc = load_json_strict(frontier_wave_path)
            _fw_items = fw_doc if isinstance(fw_doc, list) else (fw_doc.get("races") or fw_doc.get("entries") or [])
            ml_frontier_open_ids |= {
                str(r["race_id"])
                for r in _fw_items
                if isinstance(r, Mapping) and str(r.get("activation_status") or "open") == "open"
            }
    wave_d_p1_ids: set[str] = set()
    wave_d_manifest_path = DEFAULT_PROBLEMS_PATH.parent.parent / "wave_d" / "manifest.json"
    if wave_d_manifest_path.is_file():
        wd_doc = load_json_strict(wave_d_manifest_path)
        wave_d_p1_ids = {
            str(f["race_id"])
            for f in wd_doc.get("families", [])
            if isinstance(f, Mapping) and f.get("source") == "classical" and f.get("activation_status") == "open"
        }
    for cr in data.get("clean_room_self_contained_specs", []):
        cr_key = (cr["race_id"], cr["spec_version"])
        if cr_key in seen_cr:
            raise ValidationError(f"Duplicate clean_room_self_contained_specs entry: {cr_key}")
        seen_cr.add(cr_key)
        fam = fam_by_id.get(cr["race_id"])
        if fam is not None:
            for rid in fam.get("reference_ids", []):
                if data["registry_references"][rid]["production_clearance"] == "excluded_pending_legal_review":
                    raise ValidationError(
                        f"clean_room_self_contained_specs cannot clear {cr['race_id']!r}: "
                        f"family carries excluded_pending_legal_review hold on {rid!r}"
                    )
            continue
        cl = classical_by_id.get(cr["race_id"])
        if cl is not None:
            if cl.get("research_queue") is True or cl.get("status") == "pending_objective_agreement":
                raise ValidationError(
                    f"clean_room_self_contained_specs cannot clear classical research-queue proposal {cr['race_id']!r}"
                )
            if cl.get("proposed_work_unit") is None:
                raise ValidationError(
                    f"clean_room_self_contained_specs cannot clear classical proposal {cr['race_id']!r} with null work unit"
                )
            continue
        if cr["race_id"] in ml_frontier_open_ids:
            # Milestone 5 ML Frontier Wave A: tracked in challenges/ml_frontier/roadmap.json,
            # never in the frozen 144-family registry; clean-room Apache-2.0, never gm-held.
            if cr.get("gm_reciprocity_hold") is not False or cr.get("code_imported") or cr.get("test_data_imported"):
                raise ValidationError(
                    f"clean_room_self_contained_specs ML Frontier entry {cr['race_id']!r} must be import-free with no gm hold"
                )
            continue
        if cr["race_id"] in wave_d_p1_ids:
            if cr.get("gm_reciprocity_hold") is not False or cr.get("code_imported") or cr.get("test_data_imported"):
                raise ValidationError(
                    f"clean_room_self_contained_specs Wave D P1 entry {cr['race_id']!r} must be import-free with no gm hold"
                )
            continue
        raise ValidationError(
            f"clean_room_self_contained_specs references unknown family, classical proposal, ML Frontier, or Wave D P1 race: {cr['race_id']!r}"
        )

    for ext in data["expansion_external_references"]:
        if ext["code_imported"]:
            code_imported_count += 1
        if ext["test_data_imported"]:
            test_data_imported_count += 1

    # Verify coverage_summary totals against live registry/expansion/classical data
    cs = data["coverage_summary"]
    gm_fams = sorted(cites["gm"])
    non_cleared_ref_ids = {
        rid
        for rid, entry in data["registry_references"].items()
        if entry["production_clearance"] != "cleared"
    }
    only_non_cleared_fams = sum(
        1
        for fam in reg["families"]
        if fam.get("reference_ids")
        and all(rid in non_cleared_ref_ids for rid in fam["reference_ids"])
    )
    if cs["registry_reference_count"] != len(expected_refs):
        raise ValidationError("coverage_summary.registry_reference_count mismatch")
    if cs["registry_family_count"] != len(reg["families"]):
        raise ValidationError("coverage_summary.registry_family_count mismatch")
    if sorted(cs["families_citing_gm"]) != gm_fams or cs["families_citing_gm_count"] != len(gm_fams):
        raise ValidationError("coverage_summary families_citing_gm mismatch")
    if cs["families_citing_only_pending_or_excluded_refs_count"] != only_non_cleared_fams:
        raise ValidationError(
            "coverage_summary.families_citing_only_pending_or_excluded_refs_count mismatch"
        )
    if cs["canonical_expansion_proposal_count"] != pm["unique_canonical_count"]:
        raise ValidationError("coverage_summary.canonical_expansion_proposal_count mismatch")
    if cs["classical_proposal_count"] != len(cb["proposals"]):
        raise ValidationError("coverage_summary.classical_proposal_count mismatch")
    if cs["tutorial_count"] != len(data["local_tutorials"]):
        raise ValidationError("coverage_summary.tutorial_count mismatch")
    if cs["code_imported_count"] != code_imported_count:
        raise ValidationError("coverage_summary.code_imported_count mismatch")
    if cs["test_data_imported_count"] != test_data_imported_count:
        raise ValidationError("coverage_summary.test_data_imported_count mismatch")

    # Fail closed if any production-activated family references an uncleared source
    assert_no_uncleared_sources_in_production(data, registry=reg)

    return {
        "registry_references": len(expected_refs),
        "registry_families": len(reg["families"]),
        "families_citing_gm": gm_fams,
        "expansion_external_refs": len(data["expansion_external_references"]),
        "pinned_dependencies": len(data["pinned_dependencies"]),
        "tutorials": len(data["local_tutorials"]),
        "code_imported_count": code_imported_count,
        "test_data_imported_count": test_data_imported_count,
        "qualified_human_legal_reviews_completed": cs["qualified_human_legal_reviews_completed"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate Race to Zero licence and provenance audit (rtz-licence-provenance-v1)."
    )
    parser.add_argument("--path", type=Path, default=DEFAULT_PROVENANCE_PATH)
    args = parser.parse_args(argv)
    try:
        summary = validate_provenance(path=args.path)
        print(
            "LICENCE PROVENANCE VALIDATION: PASS "
            f"(refs={summary['registry_references']}, families={summary['registry_families']}, "
            f"gm_citing={len(summary['families_citing_gm'])} {summary['families_citing_gm']}, "
            f"ext_refs={summary['expansion_external_refs']}, deps={summary['pinned_dependencies']}, "
            f"tutorials={summary['tutorials']}, code_imported={summary['code_imported_count']}, "
            f"test_data_imported={summary['test_data_imported_count']}, "
            f"human_legal_reviews={summary['qualified_human_legal_reviews_completed']})"
        )
        return 0
    except ValidationError as exc:
        print(f"LICENCE PROVENANCE VALIDATION: FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
