#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Canonical structural equivalence & constraint-variant audit across open races.

Pure Python stdlib only. Read-only unless `--write` is explicitly specified.

Distinguishes three relationships strictly:
- ``proven_equivalent``: identical canonical operator AND identical resource /
  constraint envelope (exact duplicate instance; must NOT award duplicate
  discovery credit across IDs).
- ``constraint_variant``: identical canonical operator payload (e.g., identical
  ``matrix_W`` in ``C06`` vs ``I02``) with a differing resource/constraint bound
  (e.g., ``max_l1``). Kept visible as distinct constraints with explicit
  shared-group linkage.
- ``heuristic_similar``: same checker family/submode, work unit, and dimensions,
  but differing operator payload (reported for awareness only, never merged).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_OUT_PATH = REPO_ROOT / "challenges" / "equivalence_registry.json"

SCHEMA_VERSION = "rtz-equivalence-registry-v1"


def _canonical_sha256(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _canon_matrix_rows_sorted(matrix: Any) -> list[list[Any]]:
    if not isinstance(matrix, list):
        return []
    rows = [list(r) if isinstance(r, list) else [r] for r in matrix]
    return sorted(rows, key=lambda r: json.dumps(r, sort_keys=True, separators=(",", ":")))


def _canon_int_list(vals: Any) -> list[Any]:
    return list(vals) if isinstance(vals, list) else []


def fingerprint_case(
    race: Mapping[str, Any],
    case: Mapping[str, Any],
) -> dict[str, Any]:
    """Compute canonical core, full-constraint, and heuristic signatures for one case."""
    cf = str(race.get("checker_family") or "").strip()
    block = str(race.get("alg_block") or "").strip()
    submode = str(race.get("alg_submode") or "").strip()
    sd = case.get("spec_data") if isinstance(case.get("spec_data"), Mapping) else {}

    core: dict[str, Any]
    constraints: dict[str, Any]
    shape_hint: dict[str, Any]

    if block == "dag" and submode == "linear":
        core = {
            "kind": "linear",
            "num_inputs": sd.get("num_inputs"),
            "matrix_W": sd.get("matrix_W"),
        }
        # Permutation-invariant core detects identical matrices with reordered output rows.
        perm_core = {
            "kind": "linear",
            "num_inputs": sd.get("num_inputs"),
            "matrix_W_sorted_rows": _canon_matrix_rows_sorted(sd.get("matrix_W")),
        }
        constraints = {
            "max_l1": sd.get("max_l1"),
            "max_ops": sd.get("max_ops"),
        }
        m_rows = sd.get("matrix_W") if isinstance(sd.get("matrix_W"), list) else []
        shape_hint = {"num_inputs": sd.get("num_inputs"), "num_outputs": len(m_rows)}
    elif block == "dag" and submode == "arith":
        perm_core = {
            "kind": "arith",
            "num_inputs": sd.get("num_inputs"),
            "target_polys_sorted": sorted(
                sd.get("target_polys") or [],
                key=lambda p: json.dumps(p, sort_keys=True, separators=(",", ":")),
            ),
        }
        core = {
            "kind": "arith",
            "num_inputs": sd.get("num_inputs"),
            "target_polys": sd.get("target_polys"),
        }
        constraints = {
            "cost_metric": sd.get("cost_metric"),
            "max_muls": sd.get("max_muls"),
            "max_add_subs": sd.get("max_add_subs"),
            "max_coeff_abs": sd.get("max_coeff_abs"),
            "max_ops": sd.get("max_ops"),
        }
        polys = sd.get("target_polys") if isinstance(sd.get("target_polys"), list) else []
        shape_hint = {"num_inputs": sd.get("num_inputs"), "num_polys": len(polys)}
    elif block == "bitdag":
        core = {
            "kind": "bitdag",
            "submode": submode,
            "num_inputs": sd.get("num_inputs"),
            "target_truth_tables": sd.get("target_truth_tables"),
        }
        perm_core = {
            "kind": "bitdag",
            "submode": submode,
            "num_inputs": sd.get("num_inputs"),
            "target_truth_tables_sorted": sorted(
                sd.get("target_truth_tables") or [],
                key=lambda t: json.dumps(t, sort_keys=True, separators=(",", ":")),
            ),
        }
        constraints = {"cost_mode": sd.get("cost_mode"), "max_ops": sd.get("max_ops")}
        tts = sd.get("target_truth_tables") if isinstance(sd.get("target_truth_tables"), list) else []
        shape_hint = {"num_inputs": sd.get("num_inputs"), "num_outputs": len(tts)}
    elif block == "tropdag":
        core = {
            "kind": "tropdag",
            "semiring": sd.get("semiring", submode),
            "num_inputs": sd.get("num_inputs"),
            "target_matrix": sd.get("target_matrix"),
        }
        perm_core = {
            "kind": "tropdag",
            "semiring": sd.get("semiring", submode),
            "num_inputs": sd.get("num_inputs"),
            "target_matrix_sorted_rows": _canon_matrix_rows_sorted(sd.get("target_matrix")),
        }
        constraints = {"max_const_abs": sd.get("max_const_abs"), "max_ops": sd.get("max_ops")}
        tm = sd.get("target_matrix") if isinstance(sd.get("target_matrix"), list) else []
        shape_hint = {"num_inputs": sd.get("num_inputs"), "num_outputs": len(tm)}
    elif block == "memsched":
        core = {
            "kind": "memsched",
            "num_nodes": sd.get("num_nodes"),
            "nodes": sd.get("nodes"),
        }
        perm_core = core
        constraints = {
            "capacity": sd.get("capacity"),
            "allow_recompute": sd.get("allow_recompute"),
            "load_cost": sd.get("load_cost"),
            "store_cost": sd.get("store_cost"),
            "recompute_cost": sd.get("recompute_cost"),
            "max_instrs": sd.get("max_instrs"),
        }
        shape_hint = {"num_nodes": sd.get("num_nodes"), "capacity": sd.get("capacity")}
    elif block == "perm_schedule":
        core = {
            "kind": "perm_schedule",
            "num_rows": sd.get("num_rows"),
            "rows": sd.get("rows"),
        }
        perm_core = {
            "kind": "perm_schedule",
            "num_rows": sd.get("num_rows"),
            "rows_sorted": _canon_matrix_rows_sorted(sd.get("rows")),
        }
        constraints = {
            "cache_capacity": sd.get("cache_capacity"),
            "perm_table_blocks": sd.get("perm_table_blocks"),
            "restore_rows_per_block": sd.get("restore_rows_per_block"),
        }
        shape_hint = {"num_rows": sd.get("num_rows"), "cache_capacity": sd.get("cache_capacity")}
    elif block == "commsched":
        core = {
            "kind": "commsched",
            "num_ranks": sd.get("num_ranks"),
            "num_chunks": sd.get("num_chunks"),
            "edges": _canon_matrix_rows_sorted(sd.get("edges")),
            "init_masks": sd.get("init_masks"),
            "target_masks": sd.get("target_masks"),
        }
        perm_core = core
        constraints = {
            "port_limit": sd.get("port_limit"),
            "max_rounds": sd.get("max_rounds"),
            "max_transfers": sd.get("max_transfers"),
            "alpha": sd.get("alpha"),
        }
        shape_hint = {"num_ranks": sd.get("num_ranks"), "num_chunks": sd.get("num_chunks")}
    elif block in ("tiles", "groups"):
        core = {
            "kind": block,
            "rows": sd.get("rows"),
            "cols": sd.get("cols"),
            "mask_mode": sd.get("mask_mode"),
            "mask": sd.get("mask"),
            "expected_counts": _canon_int_list(sd.get("expected_counts")),
        }
        perm_core = core
        constraints = {
            "max_tiles": sd.get("max_tiles"),
            "allowed_heights": _canon_int_list(sd.get("allowed_heights")),
        }
        shape_hint = {
            "rows": sd.get("rows"),
            "cols": sd.get("cols"),
            "groups": len(sd.get("expected_counts") or []),
        }
    elif block == "network" or cf == "ComparatorNetwork":
        core = {
            "kind": "comparator",
            "submode": submode,
            "width": sd.get("width"),
            "top_k": sd.get("top_k"),
            "mid": sd.get("mid"),
            "n1": sd.get("n1"),
            "n2": sd.get("n2"),
        }
        perm_core = core
        constraints = {
            "max_comparators": sd.get("max_comparators"),
            "max_depth": sd.get("max_depth"),
            "cost_metric": sd.get("cost_metric"),
        }
        shape_hint = {"width": sd.get("width"), "top_k": sd.get("top_k"), "submode": submode}
    else:
        core = {"kind": block or cf, "submode": submode, "spec_data": dict(sd)}
        perm_core = core
        constraints = {}
        shape_hint = {"keys": sorted(sd.keys())}

    core_sha = _canonical_sha256(core)
    perm_core_sha = _canonical_sha256(perm_core)
    constraint_sha = _canonical_sha256(constraints)
    full_sha = _canonical_sha256({"core": core, "constraints": constraints})
    heuristic_sha = _canonical_sha256(
        {
            "checker_family": cf,
            "alg_block": block,
            "alg_submode": submode,
            "shape_hint": shape_hint,
        }
    )
    return {
        "race_id": str(race.get("race_id") or race.get("id") or ""),
        "spec_version": int(race.get("spec_version") or 1),
        "case_id": str(case.get("case_id") or ""),
        "checker_family": cf,
        "alg_block": block,
        "alg_submode": submode,
        "core_sha256": core_sha,
        "perm_core_sha256": perm_core_sha,
        "constraint_sha256": constraint_sha,
        "full_sha256": full_sha,
        "heuristic_sha256": heuristic_sha,
        "constraints": constraints,
        "shape_hint": shape_hint,
        "baseline_cost": case.get("baseline_cost"),
        "reference_cost": case.get("reference_cost"),
    }


def _constraint_diff_summary(items: Sequence[Mapping[str, Any]]) -> dict[str, list[Any]]:
    all_keys = sorted({k for it in items for k in (it.get("constraints") or {}).keys()})
    diffs: dict[str, list[Any]] = {}
    for k in all_keys:
        vals = [json.dumps((it.get("constraints") or {}).get(k), sort_keys=True) for it in items]
        if len(set(vals)) > 1:
            diffs[k] = [(it.get("constraints") or {}).get(k) for it in items]
    return diffs


def audit_equivalences(open_races_doc: Mapping[str, Any]) -> dict[str, Any]:
    """Audit all cases in `open_races.json` for exact duplicates, constraint variants, and similar shapes."""
    races = list(open_races_doc.get("races") or open_races_doc.get("open_races") or [])
    fps: list[dict[str, Any]] = []
    for race in races:
        for case in race.get("cases") or []:
            if isinstance(case, Mapping):
                fps.append(fingerprint_case(race, case))

    by_perm_core: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_heuristic: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for fp in fps:
        by_perm_core[fp["perm_core_sha256"]].append(fp)
        by_heuristic[fp["heuristic_sha256"]].append(fp)

    equivalence_groups: list[dict[str, Any]] = []
    proven_equiv_case_ids: set[str] = set()
    constraint_variant_case_ids: set[str] = set()
    case_to_group: dict[str, str] = {}

    for perm_sha, members in sorted(by_perm_core.items()):
        if len(members) < 2:
            continue
        members_sorted = sorted(members, key=lambda m: (m["race_id"], m["case_id"]))
        distinct_full = {m["full_sha256"] for m in members_sorted}
        distinct_constraints = {m["constraint_sha256"] for m in members_sorted}
        if len(distinct_full) == 1 or len(distinct_constraints) == 1:
            relation = "proven_equivalent"
            for m in members_sorted:
                proven_equiv_case_ids.add(m["case_id"])
        else:
            relation = "constraint_variant"
            for m in members_sorted:
                constraint_variant_case_ids.add(m["case_id"])

        group_id = f"EQ-{perm_sha[:10]}"
        for m in members_sorted:
            case_to_group[m["case_id"]] = group_id

        diffs = _constraint_diff_summary(members_sorted)
        # Also identify exact-duplicate subgroups inside a constraint_variant group (e.g. memsched siblings).
        by_full: dict[str, list[str]] = defaultdict(list)
        for m in members_sorted:
            by_full[m["full_sha256"]].append(m["case_id"])
        identical_subgroups = [
            sorted(cids) for cids in by_full.values() if len(cids) >= 2
        ]
        equivalence_groups.append(
            {
                "group_id": group_id,
                "relationship": relation,
                "checker_family": members_sorted[0]["checker_family"],
                "alg_block": members_sorted[0]["alg_block"],
                "alg_submode": members_sorted[0]["alg_submode"],
                "canonical_core_sha256": perm_sha,
                "member_case_ids": [m["case_id"] for m in members_sorted],
                "member_race_ids": sorted({m["race_id"] for m in members_sorted}),
                "constraint_differences": diffs,
                "identical_constraint_subgroups": sorted(identical_subgroups),
                "members": [
                    {
                        "case_id": m["case_id"],
                        "race_id": m["race_id"],
                        "spec_version": m["spec_version"],
                        "core_sha256": m["core_sha256"],
                        "full_sha256": m["full_sha256"],
                        "constraints": m["constraints"],
                    }
                    for m in members_sorted
                ],
                "note": (
                    "Exact duplicate core operator and constraints — treat as single discovery target."
                    if relation == "proven_equivalent"
                    else (
                        "Identical canonical core operator with distinct resource/constraint bounds "
                        f"({', '.join(sorted(diffs.keys())) or 'constraints'})."
                    )
                ),
            }
        )

    heuristic_groups: list[dict[str, Any]] = []
    for h_sha, members in sorted(by_heuristic.items()):
        if len(members) < 2:
            continue
        distinct_cores = {m["perm_core_sha256"] for m in members}
        if len(distinct_cores) <= 1:
            continue  # Already captured in equivalence_groups.
        heuristic_groups.append(
            {
                "group_id": f"SIM-{h_sha[:10]}",
                "relationship": "heuristic_similar",
                "checker_family": members[0]["checker_family"],
                "alg_block": members[0]["alg_block"],
                "alg_submode": members[0]["alg_submode"],
                "shape_hint": members[0]["shape_hint"],
                "member_case_ids": sorted(m["case_id"] for m in members),
                "distinct_core_count": len(distinct_cores),
            }
        )

    # Race-level application aliases where all cases of two races share a core fingerprint.
    race_members: dict[str, set[str]] = defaultdict(set)
    for g in equivalence_groups:
        rids = tuple(g["member_race_ids"])
        if len(rids) >= 2:
            race_members[",".join(rids)].add(g["group_id"])
    application_aliases = [
        {
            "race_ids": pair.split(","),
            "shared_group_ids": sorted(gids),
            "policy": "Disclose shared underlying kernel; evaluate constraint-tighter variant carefully before awarding duplicate discovery credit.",
        }
        for pair, gids in sorted(race_members.items())
    ]

    total_cases = len(fps)
    # Redundant duplicates = extra copies beyond 1 canonical representative per proven_equivalent group.
    redundant_exact = sum(
        len(g["member_case_ids"]) - 1
        for g in equivalence_groups
        if g["relationship"] == "proven_equivalent"
    )
    redundant_exact_incl_subgroups = sum(
        sum(len(sg) - 1 for sg in (g.get("identical_constraint_subgroups") or ()))
        for g in equivalence_groups
    )
    redundant_variant = sum(
        len(g["member_case_ids"]) - 1
        for g in equivalence_groups
        if g["relationship"] == "constraint_variant"
    )
    duplicate_pct = round(100.0 * redundant_exact / total_cases, 2) if total_cases else 0.0
    duplicate_incl_subgroups_pct = (
        round(100.0 * redundant_exact_incl_subgroups / total_cases, 2) if total_cases else 0.0
    )
    variant_pct = round(100.0 * redundant_variant / total_cases, 2) if total_cases else 0.0
    shared_pct = round(100.0 * (redundant_exact + redundant_variant) / total_cases, 2) if total_cases else 0.0

    return {
        "schema_version": SCHEMA_VERSION,
        "generated_by": "tools/equivalence_audit.py",
        "generated_at_utc": datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "total_races_audited": len(races),
        "total_cases_audited": total_cases,
        "proven_equivalent_groups": sum(1 for g in equivalence_groups if g["relationship"] == "proven_equivalent"),
        "constraint_variant_groups": sum(1 for g in equivalence_groups if g["relationship"] == "constraint_variant"),
        "heuristic_similar_groups": len(heuristic_groups),
        "redundant_exact_cases": redundant_exact,
        "redundant_exact_cases_incl_subgroups": redundant_exact_incl_subgroups,
        "redundant_variant_cases": redundant_variant,
        "duplicate_percentage": duplicate_pct,
        "duplicate_percentage_incl_subgroups": duplicate_incl_subgroups_pct,
        "constraint_variant_percentage": variant_pct,
        "equivalent_or_variant_percentage": shared_pct,
        "case_to_group_id": case_to_group,
        "equivalence_groups": equivalence_groups,
        "heuristic_similar_groups_detail": heuristic_groups,
        "application_aliases": application_aliases,
        "anti_farming_policy": {
            "proven_equivalent": "Zero duplicate discovery points across proven_equivalent aliases; route contributors to the canonical race ID.",
            "constraint_variant": "Credit only genuine improvements satisfying the tighter constraint envelope that are not copied verbatim from a looser sibling.",
            "heuristic_similar": "Independent problems; full normal discovery credit applies.",
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit open races for structural equivalence.")
    parser.add_argument("--open-races", type=Path, default=DEFAULT_OPEN_RACES_PATH)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    parser.add_argument("--write", action="store_true", help="Write report JSON to --out.")
    args = parser.parse_args(argv)

    doc = json.loads(args.open_races.read_text(encoding="utf-8"))
    report = audit_equivalences(doc)
    if args.write:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {args.out}")
    else:
        print(
            json.dumps(
                {
                    k: report[k]
                    for k in (
                        "total_races_audited",
                        "total_cases_audited",
                        "proven_equivalent_groups",
                        "constraint_variant_groups",
                        "heuristic_similar_groups",
                        "duplicate_percentage",
                        "constraint_variant_percentage",
                        "application_aliases",
                    )
                },
                indent=2,
                sort_keys=True,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
