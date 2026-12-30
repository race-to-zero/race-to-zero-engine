#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Idempotent Wave C staging & verification script (36 families / 108 cases).

Generates ``challenges/<ID>/v1/`` via ``tools.wave_c_frontier_generator`` and verifies
EVERY baseline & reference ``.sbean`` file through:
  1. ``challenges.packages.validate_challenge_package``
  2. ``checkers.bean.sbean.validate_sbean`` + ``lower_sbean_to_race_ir``
  3. ``checkers.replay._build_open_race_snippet`` exact cost equality
  4. Rejection of BOTH ``tests/invalid_case1.sbean`` AND a freshly mutated invalid ``.sbean``

Writes ONLY ``challenges/<ID>/v1/**`` (new Wave C ML* IDs) and ``challenges/wave_c/manifest.json``.
NEVER mutates ``challenges/open_races.json``, ``challenges/headroom_report.json``,
``challenges/registry/problems.json``, or ``challenges/ml_frontier/roadmap.json``.

Usage:
    python3 -m tools.activate_wave_c --dry-run
    python3 -m tools.activate_wave_c --write
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean
from tools.wave_c_frontier_generator import (
    ALLOWED_DIFFICULTIES,
    ALLOWED_INCUMBENT_PROVENANCES,
    GENERATOR_ID,
    GENERATOR_VERSION,
    WAVE_C_BUILDERS,
    WAVE_C_IDS,
    generate_wave_c,
    write_wave_c_package,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"
MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_c" / "manifest.json"


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _mutate_sbean_invalid(raw: str, checker_family: str) -> str:
    """Create a deterministic mutated negative `.sbean` distinct from tests/invalid_case1.sbean."""
    if checker_family == "BilinearTensor":
        # Corrupt the header race/case or drop a term and flip coefficient sign.
        mutated = re.sub(r"\(\d+,\s*(-?\d+)\)", lambda m: "(0, 0)", raw, count=1)
        if mutated != raw:
            return mutated
    if checker_family == "QuantizedLinear":
        return raw.replace("out[0] = ", "out[0] = x0; // corrupted\n    out[0] = ", 1)
    if checker_family == "ArithmeticCircuit":
        return re.sub(r"out \[\s*([A-Za-z0-9\[\]]+)", r"out [99999", raw, count=1)
    if checker_family == "FusionRematDAG":
        return re.sub(r"\b(?:load|compute|store|evict)\(\d+\);", "compute(255);", raw, count=1)
    if checker_family == "CommunicationSchedule":
        return re.sub(r"\b(?:send|reduce)\s+\d+\s*->\s*\d+\s+chunk\s+\d+;", "send 0 -> 0 chunk 0;", raw, count=1)
    if checker_family == "ExactTilingSchedule":
        if "tile(" in raw:
            return re.sub(r"tile\(\d+,\s*\d+,\s*\d+,\s*\d+\);", "tile(0, 1, 0, 1); tile(0, 1, 0, 1);", raw, count=1)
        return re.sub(r"tile_count:\s*\d+", "tile_count: 999999", raw, count=1)
    if checker_family == "PermutationCache":
        return re.sub(r"row_order\[\d+\]\s*=\s*\[(\d+),\s*(\d+)", r"row_order[1] = [\1, \1", raw, count=1)
    return raw + "\nunsafe_oracle();\n"


def _assert_rejected(raw: str, entry: dict[str, Any], *, open_races_path: Path, label: str) -> None:
    try:
        v = sbean.validate_sbean(raw, open_races_path=open_races_path)
        if not v.valid:
            return
        low = sbean.lower_sbean_to_race_ir(raw, open_races_path=open_races_path)
        ok, _, _, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
        if ok:
            raise RuntimeError(f"{label}: negative/mutated .sbean unexpectedly accepted!")
    except (sbean.SBeanError, replay.ValidationError, ValueError, KeyError, IndexError):
        return


def _build_temp_open_entry(pkg: dict[str, Any], roadmap_entry: dict[str, Any], domains: dict[str, str]) -> dict[str, Any]:
    """Build a temporary open_races.json-shaped entry for sbean/replay verification only."""
    rid = pkg["race_id"]
    return {
        "race_id": rid,
        "slug": f"{rid.lower()}-v1",
        "version": "v1",
        "spec_version": 1,
        "title": pkg["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": domains.get(str(roadmap_entry["domain_key"]), str(roadmap_entry["domain_key"])),
        "package_path": pkg["package_path"],
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": bool(pkg["requires_backward"]),
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": pkg["checker_family"],
        "lean_module": pkg["lean_module"],
        "lean_theorem": pkg["lean_theorem"],
        "alg_block": pkg["alg_block"],
        "alg_submode": pkg["alg_submode"],
        "work_unit": pkg["work_unit"],
        "summary": str(roadmap_entry["why_it_matters"]),
        "scope_disclaimer": pkg["scope_disclaimer"],
        "contract_classification": pkg["contract_classification"],
        "executable_scope_note": pkg["executable_scope_note"],
        "difficulty": pkg["difficulty"],
        "incumbent_provenance": pkg["incumbent_provenance"],
        "workstream": pkg["workstream"],
        "ml_frontier": {
            "ml_id": rid,
            "priority": roadmap_entry["priority"],
            "wave": "C",
            "workstream": pkg["workstream"],
            "domain_key": roadmap_entry["domain_key"],
            "impact_area": roadmap_entry["impact_area"],
            "generator_digest": pkg["generator_digest"],
        },
        "baseline_total_cost": sum(int(c["baseline_cost"]) for c in pkg["cases"]),
        "reference_total_cost": sum(int(c["reference_cost"]) for c in pkg["cases"]),
        "cases": [
            {
                "case_id": c["case_id"],
                "difficulty": c["difficulty"],
                "difficulty_tier": c["difficulty_tier"],
                "incumbent_provenance": c["incumbent_provenance"],
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                **({"literature_note": c["literature_note"]} if "literature_note" in c else {}),
            }
            for c in pkg["cases"]
        ],
    }


def _verify_package(entry: dict[str, Any], pkg_dir: Path, *, open_races_path: Path) -> dict[str, Any]:
    validate_challenge_package(pkg_dir)
    verified_cases = []
    pos_count = 0
    for c in entry["cases"]:
        cid = c["case_id"]
        if c["difficulty"] not in ALLOWED_DIFFICULTIES:
            raise RuntimeError(f"{cid}: invalid difficulty {c['difficulty']!r}")
        if c["incumbent_provenance"] not in ALLOWED_INCUMBENT_PROVENANCES:
            raise RuntimeError(f"{cid}: invalid provenance {c['incumbent_provenance']!r}")
        hashes: dict[str, str] = {}
        for label, sf in (
            ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
            ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
        ):
            raw = sf.read_text(encoding="utf-8")
            v = sbean.validate_sbean(raw, open_races_path=open_races_path)
            if not v.valid:
                raise RuntimeError(f"{sf}: sbean rejected: {v.reason}")
            low = sbean.lower_sbean_to_race_ir(raw, open_races_path=open_races_path)
            ok, cost, err, _snip, _req, _mthm = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
            if not ok:
                raise RuntimeError(f"{sf}: replay snippet failed: {err}")
            if cost != c[f"{label}_cost"]:
                raise RuntimeError(f"{sf}: derived cost {cost} != declared {c[f'{label}_cost']}")
            hashes[f"{label}_sbean_sha256"] = _sha256_text(raw)
            pos_count += 1
        verified_cases.append({"case_id": cid, **hashes})

    inv_path = pkg_dir / "tests" / "invalid_case1.sbean"
    inv_raw = inv_path.read_text(encoding="utf-8")
    _assert_rejected(inv_raw, entry, open_races_path=open_races_path, label=str(inv_path))

    ref0_raw = (pkg_dir / "examples" / f"reference_{entry['cases'][0]['case_id']}.sbean").read_text(encoding="utf-8")
    mut_raw = _mutate_sbean_invalid(ref0_raw, entry["checker_family"])
    if mut_raw == ref0_raw:
        raise RuntimeError(f"{entry['race_id']}: mutation failed to alter reference.sbean")
    _assert_rejected(mut_raw, entry, open_races_path=open_races_path, label=f"{entry['race_id']}:mutated")

    return {"positive_verified": pos_count, "negative_rejected": 2, "verified_cases": verified_cases}


def run_activate_wave_c(*, write: bool) -> dict[str, Any]:
    open_doc = _load_json(OPEN_RACES_PATH)
    existing_open_ids = {str(r["race_id"]) for r in open_doc["races"]}
    overlap = sorted(set(WAVE_C_IDS) & existing_open_ids)
    if overlap:
        raise RuntimeError(f"Wave C IDs collide with already-open races: {overlap}")

    roadmap = _load_json(ROADMAP_PATH)
    rm_by_id = {str(f["ml_id"]): f for f in roadmap["families"]}
    domains = {str(d["domain_key"]): str(d["label"]) for d in roadmap["domains"]}

    if not write:
        # Pure in-memory build + verification via temp directory (zero repo writes).
        doc = generate_wave_c(write=False)
        with tempfile.TemporaryDirectory(prefix="rtz_wave_c_dry_") as td:
            td_path = Path(td)
            entries: list[dict[str, Any]] = []
            for rid in WAVE_C_IDS:
                built = WAVE_C_BUILDERS[rid]()
                rm = rm_by_id[rid]
                pkg_meta = {
                    "race_id": rid,
                    "title": rm["title"],
                    "workstream": built["workstream"],
                    "checker_family": built["checker_family"],
                    "lean_module": built["lean_module"],
                    "lean_theorem": built["lean_theorem"],
                    "alg_block": built["alg_block"],
                    "alg_submode": built["alg_submode"],
                    "contract_classification": built["contract_classification"],
                    "executable_scope_note": built["executable_scope_note"],
                    "scope_disclaimer": built["scope_disclaimer"],
                    "equivalence_audit_note": built["equivalence_audit_note"],
                    "work_unit": built["work_unit"],
                    "requires_backward": built["requires_backward"],
                    "difficulty": built["difficulty"],
                    "incumbent_provenance": built["incumbent_provenance"],
                    "generator_digest": "dry-run",
                    "package_path": f"challenges/{rid}/v1",
                    "cases": [
                        {
                            "case_id": c["case_id"],
                            "difficulty": c["difficulty"],
                            "difficulty_tier": c["difficulty_tier"],
                            "incumbent_provenance": c["incumbent_provenance"],
                            "baseline_cost": c["baseline_cost"],
                            "reference_cost": c["reference_cost"],
                            "spec_data": c["spec_data"],
                            **({"literature_note": c["literature_note"]} if "literature_note" in c else {}),
                        }
                        for c in built["cases"]
                    ],
                }
                entries.append(_build_temp_open_entry(pkg_meta, rm, domains))
            tmp_open = td_path / "open_races.json"
            merged_open = dict(open_doc)
            merged_open["races"] = list(open_doc["races"]) + entries
            tmp_open.write_text(json.dumps(merged_open), encoding="utf-8")

            pos_total = 0
            neg_total = 0
            for rid, entry in zip(WAVE_C_IDS, entries):
                built = WAVE_C_BUILDERS[rid]()
                for c in built["cases"]:
                    for lbl, s_text in (("baseline", c["baseline_sbean"]), ("reference", c["reference_sbean"])):
                        v = sbean.validate_sbean(s_text, open_races_path=tmp_open)
                        if not v.valid:
                            raise RuntimeError(f"{rid} {c['case_id']} {lbl}: {v.reason}")
                        low = sbean.lower_sbean_to_race_ir(s_text, open_races_path=tmp_open)
                        ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        if not ok or cost != c[f"{lbl}_cost"]:
                            raise RuntimeError(f"{rid} {c['case_id']} {lbl}: ok={ok} cost={cost} exp={c[f'{lbl}_cost']} err={err}")
                        pos_total += 1
                _assert_rejected(built["cases"][0]["invalid_sbean"], entry, open_races_path=tmp_open, label=f"{rid}:invalid")
                mut = _mutate_sbean_invalid(built["cases"][0]["reference_sbean"], entry["checker_family"])
                _assert_rejected(mut, entry, open_races_path=tmp_open, label=f"{rid}:mutated")
                neg_total += 2
        return {
            "mode": "dry-run",
            "wave_c_family_count": doc["generated_packages"],
            "wave_c_case_count": doc["total_cases"],
            "existing_open_overlap": 0,
            "positive_sbean_verified": pos_total,
            "negative_sbean_rejected": neg_total,
            "counts_by_workstream": doc["counts_by_workstream"],
            "counts_by_checker_family": doc["counts_by_checker_family"],
            "counts_by_case_difficulty": doc["counts_by_case_difficulty"],
            "counts_by_incumbent_provenance": doc["counts_by_incumbent_provenance"],
        }

    # --write: emit packages under challenges/<ID>/v1/ and manifest under challenges/wave_c/manifest.json.
    gen_doc = generate_wave_c(write=True)
    entries = [_build_temp_open_entry(p, rm_by_id[p["race_id"]], domains) for p in gen_doc["packages"]]

    pos_total = 0
    neg_total = 0
    manifest_families: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="rtz_wave_c_chk_") as td:
        tmp_open = Path(td) / "open_races.json"
        merged_open = dict(open_doc)
        merged_open["races"] = list(open_doc["races"]) + entries
        tmp_open.write_text(json.dumps(merged_open), encoding="utf-8")

        for pkg, entry in zip(gen_doc["packages"], entries):
            pkg_dir = REPO_ROOT / pkg["package_path"]
            ver = _verify_package(entry, pkg_dir, open_races_path=tmp_open)
            pos_total += ver["positive_verified"]
            neg_total += ver["negative_rejected"]
            sha_by_cid = {vc["case_id"]: vc for vc in ver["verified_cases"]}
            manifest_families.append({
                "race_id": pkg["race_id"],
                "title": pkg["title"],
                "workstream": pkg["workstream"],
                "domain_key": rm_by_id[pkg["race_id"]]["domain_key"],
                "impact_area": rm_by_id[pkg["race_id"]]["impact_area"],
                "checker_family": pkg["checker_family"],
                "lean_module": pkg["lean_module"],
                "lean_theorem": pkg["lean_theorem"],
                "alg_block": pkg["alg_block"],
                "alg_submode": pkg["alg_submode"],
                "package_path": pkg["package_path"],
                "activation_status": "review",
                "difficulty": pkg["difficulty"],
                "incumbent_provenance": pkg["incumbent_provenance"],
                "contract_classification": pkg["contract_classification"],
                "executable_scope_note": pkg["executable_scope_note"],
                "scope_disclaimer": pkg["scope_disclaimer"],
                "equivalence_audit_note": pkg["equivalence_audit_note"],
                "work_unit": pkg["work_unit"],
                "requires_backward": pkg["requires_backward"],
                "generator_digest": pkg["generator_digest"],
                "sbean_verified": True,
                "replay_snippet_verified": True,
                "negative_and_mutated_rejected": True,
                "cases": [
                    {
                        "case_id": c["case_id"],
                        "difficulty": c["difficulty"],
                        "difficulty_tier": c["difficulty_tier"],
                        "incumbent_provenance": c["incumbent_provenance"],
                        "baseline_cost": c["baseline_cost"],
                        "reference_cost": c["reference_cost"],
                        "baseline_sbean_sha256": sha_by_cid[c["case_id"]]["baseline_sbean_sha256"],
                        "reference_sbean_sha256": sha_by_cid[c["case_id"]]["reference_sbean_sha256"],
                        **({"literature_note": c["literature_note"]} if "literature_note" in c else {}),
                    }
                    for c in pkg["cases"]
                ],
            })

    by_fam_diff = Counter(f["difficulty"] for f in manifest_families)
    manifest = {
        "schema_version": "rtz-wave-c-manifest-v1",
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "status": "staged_for_integration",
        "note": (
            "All 36 Wave C families (108 cases) are staged under challenges/<ID>/v1/ and verified with "
            "validate_challenge_package, sbean.py, replay._build_open_race_snippet, and negative+mutated "
            "rejections. challenges/open_races.json (175 open races) is intentionally left untouched for coordinator integration."
        ),
        "existing_open_race_count": len(existing_open_ids),
        "existing_open_overlap": 0,
        "wave_c_family_count": len(manifest_families),
        "wave_c_case_count": sum(len(f["cases"]) for f in manifest_families),
        "positive_sbean_verified": pos_total,
        "negative_sbean_rejected": neg_total,
        "counts_by_workstream": gen_doc["counts_by_workstream"],
        "counts_by_checker_family": gen_doc["counts_by_checker_family"],
        "counts_by_family_difficulty": dict(sorted(by_fam_diff.items())),
        "counts_by_case_difficulty": gen_doc["counts_by_case_difficulty"],
        "counts_by_incumbent_provenance": gen_doc["counts_by_incumbent_provenance"],
        "families": manifest_families,
    }
    MANIFEST_PATH.parent.mkdir(parents=True, exist_ok=True)
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    return {
        "mode": "write",
        "manifest_path": str(MANIFEST_PATH.relative_to(REPO_ROOT)),
        "wave_c_family_count": manifest["wave_c_family_count"],
        "wave_c_case_count": manifest["wave_c_case_count"],
        "existing_open_overlap": 0,
        "positive_sbean_verified": pos_total,
        "negative_sbean_rejected": neg_total,
        "counts_by_workstream": manifest["counts_by_workstream"],
        "counts_by_checker_family": manifest["counts_by_checker_family"],
        "counts_by_family_difficulty": manifest["counts_by_family_difficulty"],
        "counts_by_case_difficulty": manifest["counts_by_case_difficulty"],
        "counts_by_incumbent_provenance": manifest["counts_by_incumbent_provenance"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage and verify Wave C Frontier packages (36 families / 108 cases).")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--dry-run", action="store_true", help="Verify in memory without writing packages.")
    grp.add_argument("--write", action="store_true", help="Write challenges/<ID>/v1/ and challenges/wave_c/manifest.json.")
    args = parser.parse_args(argv)
    print(json.dumps(run_activate_wave_c(write=bool(args.write)), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
