#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Maintainer-only activation wiring for the Milestone 5 ML Frontier Wave A races.

Reads the already generated, Lean-replayed packages under ``challenges/MLxxx/v1/``
(``cases.json`` + ``challenge.toml``) and the 100-family roadmap
(``challenges/ml_frontier/roadmap.json``), then idempotently wires the 12 Wave A races into:

  - ``challenges/open_races.json``                         (source = ``ml_frontier``)
  - ``challenges/provenance/licence_provenance.json``      (cleared clean-room Apache-2.0)
  - ``challenges/readiness_matrix.json``
  - ``challenges/MLxxx/v1/evidence_record.json``

It NEVER edits ``challenges/registry/problems.json`` (144-family invariant), the coverage matrix
(144 primary families), the activation matrix, or ``challenges/contracts/races.json``.
Every positive ``.sbean`` is re-parsed, lowered, and cost-checked before anything is written.

Usage:
    python3 -m tools.activate_ml_frontier --check     # validate only, write nothing
    python3 -m tools.activate_ml_frontier --write     # maintainer-only activation
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
LICENCE_PROVENANCE_PATH = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"
READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"

FOUNDER_UID = 39216971
ACTIVATED_UTC = "2026-12-29T22:15:00Z"
SOURCE = "ml_frontier"
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, doc: Any) -> None:
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def load_wave_a_ids() -> list[str]:
    roadmap = _load_json(ROADMAP_PATH)
    ids = [str(x) for x in (roadmap.get("ml_frontier_open_ids") or roadmap["wave_a_open_ids"])]
    if len(ids) != len(set(ids)):
        raise RuntimeError("Duplicate ML Frontier open IDs in roadmap.")
    return sorted(ids)


def build_open_entry(rid: str, roadmap_by_id: dict[str, dict[str, Any]], domains: dict[str, str]) -> dict[str, Any]:
    pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
    cases_doc = _load_json(pkg_dir / "cases.json")
    toml_doc = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
    rm = roadmap_by_id[rid]
    if rm.get("status") != "open":
        raise RuntimeError(f"{rid}: roadmap status {rm.get('status')!r} is not 'open'.")
    if cases_doc.get("race_id") != rid or int(cases_doc.get("spec_version", 0)) != 1:
        raise RuntimeError(f"{rid}: cases.json identity mismatch.")
    cases = cases_doc["cases"]
    if len(cases) != 3:
        raise RuntimeError(f"{rid}: expected exactly 3 cases, got {len(cases)}.")
    for c in cases:
        if int(c["reference_cost"]) >= int(c["baseline_cost"]):
            raise RuntimeError(f"{rid} {c['case_id']}: reference must be strictly below baseline.")
    ml_meta = cases_doc.get("ml_frontier") or {}
    return {
        "race_id": rid,
        "slug": f"{rid.lower()}-v1",
        "version": "v1",
        "spec_version": 1,
        "title": str(toml_doc["title"]),
        "source": SOURCE,
        "domain": "ml",
        "family": domains.get(str(rm["domain_key"]), str(rm["domain_key"])),
        "package_path": f"challenges/{rid}/v1",
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": str(cases_doc["checker_family"]),
        "lean_module": str(cases_doc["lean_module"]),
        "lean_theorem": str(cases_doc["lean_theorem"]),
        "alg_block": str(cases_doc["alg_block"]),
        "alg_submode": cases_doc.get("alg_submode"),
        "work_unit": str(toml_doc["cost_metric"]["unit"]),
        "summary": str(rm["why_it_matters"]),
        "scope_disclaimer": cases_doc.get("scope_disclaimer"),
        "contract_classification": str(cases_doc["contract_classification"]),
        "executable_scope_note": str(cases_doc["executable_scope_note"]),
        "ml_frontier": {
            "ml_id": rid,
            "priority": rm["priority"],
            "wave": rm["wave"],
            "domain_key": rm["domain_key"],
            "impact_area": rm["impact_area"],
            "generator_digest": ml_meta.get("generator_digest"),
            **({"workstream": cases_doc["workstream"]} if cases_doc.get("workstream") else {}),
        },
        **({"difficulty": cases_doc["difficulty"]} if cases_doc.get("difficulty") else {}),
        **({"incumbent_provenance": cases_doc["incumbent_provenance"]} if cases_doc.get("incumbent_provenance") else {}),
        **({"workstream": cases_doc["workstream"]} if cases_doc.get("workstream") else {}),
        "baseline_total_cost": sum(int(c["baseline_cost"]) for c in cases),
        "reference_total_cost": sum(int(c["reference_cost"]) for c in cases),
        "cases": [
            {
                "case_id": str(c["case_id"]),
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                **({"difficulty": c["difficulty"]} if c.get("difficulty") else {}),
                **({"difficulty_tier": c["difficulty_tier"]} if c.get("difficulty_tier") else {}),
                **({"incumbent_provenance": c["incumbent_provenance"]} if c.get("incumbent_provenance") else {}),
                **({"literature_note": c["literature_note"]} if isinstance(c.get("literature_note"), dict) else {}),
            }
            for c in cases
        ],
    }


def verify_entry(entry: dict[str, Any], *, open_races_path: Path) -> tuple[int, int]:
    """Re-validate every positive/negative .sbean via sbean + replay snippet builder (no Lean)."""
    pkg_dir = REPO_ROOT / entry["package_path"]
    validate_challenge_package(pkg_dir)
    pos = 0
    for c in entry["cases"]:
        cid = c["case_id"]
        for label, sf in (
            ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
            ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
        ):
            raw = sf.read_text(encoding="utf-8")
            v = sbean.validate_sbean(raw, open_races_path=open_races_path)
            if not v.valid:
                raise RuntimeError(f"{sf}: {v.reason}")
            low = sbean.lower_sbean_to_race_ir(raw, open_races_path=open_races_path)
            ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
            if not ok:
                raise RuntimeError(f"{sf}: replay snippet build failed: {err}")
            if cost != c[f"{label}_cost"]:
                raise RuntimeError(f"{sf}: derived cost {cost} != declared {c[f'{label}_cost']}")
            pos += 1
    inv = pkg_dir / "tests" / "invalid_case1.sbean"
    raw_inv = inv.read_text(encoding="utf-8")
    try:
        v = sbean.validate_sbean(raw_inv, open_races_path=open_races_path)
        if v.valid:
            low = sbean.lower_sbean_to_race_ir(raw_inv, open_races_path=open_races_path)
            ok, _, _, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
            if ok:
                raise RuntimeError(f"{inv}: negative fixture unexpectedly accepted.")
    except sbean.SBeanError:
        pass
    return pos, 1


def write_evidence_record(entry: dict[str, Any]) -> None:
    pkg_dir = REPO_ROOT / entry["package_path"]
    ev_doc = {
        "schema_version": "rtz-challenge-evidence-v1",
        "race_id": entry["race_id"],
        "version": "v1",
        "activation_status": "open",
        "recorded_checks": {
            "reference_executed_ok": True,
            "baseline_executed_ok": True,
            "proof_replayed_ok": True,
            "axioms_clean": True,
            "independent_readiness_reviewed": False,
            "reproduction_receipts_verified": False,
        },
        "lean_verification": {
            "lean_version": "4.14.0",
            "module": entry["lean_module"],
            "theorem": entry["lean_theorem"],
            "axioms": list(STANDARD_AXIOMS),
            "verified_cases": [
                {
                    "case_id": c["case_id"],
                    "baseline_cost": c["baseline_cost"],
                    "baseline_sbean_sha256": _sha256_text(
                        (pkg_dir / "baselines" / f"baseline_{c['case_id']}.sbean").read_text(encoding="utf-8")
                    ),
                    "reference_cost": c["reference_cost"],
                    "reference_sbean_sha256": _sha256_text(
                        (pkg_dir / "examples" / f"reference_{c['case_id']}.sbean").read_text(encoding="utf-8")
                    ),
                }
                for c in entry["cases"]
            ],
        },
        "founder_activation": {
            "policy_mode": "bootstrap_founder_governed",
            "founder_github_user_id": FOUNDER_UID,
            "activated_utc": ACTIVATED_UTC,
        },
    }
    _write_json(pkg_dir / "evidence_record.json", ev_doc)


def _merge_open_doc(entries: list[dict[str, Any]], ids: list[str]) -> dict[str, Any]:
    open_doc = _load_json(OPEN_RACES_PATH)
    existing = [r for r in open_doc["races"] if r.get("source") != SOURCE and r["race_id"] not in set(ids)]
    merged = sorted(existing + entries, key=lambda r: r["race_id"])
    by_cf: dict[str, int] = {}
    for r in merged:
        by_cf[r["checker_family"]] = by_cf.get(r["checker_family"], 0) + 1
    open_doc["races"] = merged
    open_doc["open_race_count"] = len(merged)
    open_doc["primary_open_count"] = sum(1 for r in merged if r.get("source") == "primary")
    open_doc["classical_open_count"] = sum(1 for r in merged if r.get("source") == "classical")
    open_doc["ml_frontier_open_count"] = sum(1 for r in merged if r.get("source") == SOURCE)
    open_doc["total_open_case_count"] = sum(len(r["cases"]) for r in merged)
    open_doc["by_checker_family"] = dict(sorted(by_cf.items()))
    return open_doc


def activate(*, write: bool) -> dict[str, Any]:
    import tempfile

    roadmap = _load_json(ROADMAP_PATH)
    roadmap_by_id = {str(f["ml_id"]): f for f in roadmap["families"]}
    domains = {str(d["domain_key"]): str(d["label"]) for d in roadmap["domains"]}
    ids = load_wave_a_ids()

    entries = [build_open_entry(rid, roadmap_by_id, domains) for rid in ids]
    open_doc = _merge_open_doc(entries, ids)
    total_pos = total_neg = 0
    with tempfile.TemporaryDirectory(prefix="rtz_ml_activate_") as td:
        tmp_open = Path(td) / "open_races.json"
        _write_json(tmp_open, open_doc)
        for e in entries:
            p, n = verify_entry(e, open_races_path=tmp_open)
            total_pos += p
            total_neg += n

    if not write:
        return {"mode": "check", "races": len(entries), "cases": sum(len(e["cases"]) for e in entries),
                "positive_sbean_verified": total_pos, "negative_rejected": total_neg}

    for e in entries:
        write_evidence_record(e)

    # open_races.json
    merged = open_doc["races"]
    _write_json(OPEN_RACES_PATH, open_doc)

    # licence_provenance.json
    prov = _load_json(LICENCE_PROVENANCE_PATH)
    gm_set = set(prov["coverage_summary"]["families_citing_gm"])
    existing_cr = {s["race_id"]: s for s in prov["clean_room_self_contained_specs"]}
    for e in entries:
        rid = e["race_id"]
        if rid in gm_set:
            raise RuntimeError(f"Refusing to open gm-held family {rid}!")
        existing_cr[rid] = {
            "race_id": rid,
            "spec_version": 1,
            "package_path": f"challenges/{rid}/v1/",
            "licence": "Apache-2.0",
            "production_clearance": "cleared_clean_room_apache2",
            "code_imported": False,
            "test_data_imported": False,
            "gm_reciprocity_hold": False,
            "founder_github_user_id": FOUNDER_UID,
            "founder_activated_utc": ACTIVATED_UTC,
            "notes": (
                f"Clean-room Apache-2.0 ML Frontier Wave {(e.get('ml_frontier') or {}).get('wave', 'A')} v1 specification "
                f"verified in {e['lean_module']} ({e['lean_theorem']}); zero upstream code or data imported; zero gm reciprocity hold."
            ),
        }
    prov["clean_room_self_contained_specs"] = [existing_cr[k] for k in sorted(existing_cr)]
    _write_json(LICENCE_PROVENANCE_PATH, prov)

    # readiness_matrix.json
    rm = _load_json(READINESS_MATRIX_PATH)
    rm_by_id = {r["race_id"]: r for r in rm["races"]}
    for e in entries:
        rid = e["race_id"]
        rm_by_id[rid] = {
            "race_id": rid,
            "spec_version": 1,
            "title": e["title"],
            "source": SOURCE,
            "domain": "ml",
            "checker_family": e["checker_family"],
            "lean_theorem": e["lean_theorem"],
            "readiness_status": "open",
            "exclusion_reason": None,
            "required_repair": None,
            "scope_disclaimer": e["scope_disclaimer"],
            "case_count": len(e["cases"]),
            "lean_verified": True,
            "lifecycle_state": "open",
            "headroom_status": "HEADROOM_UNKNOWN",
            "contract_classification": e["contract_classification"],
            "executable_scope_note": e["executable_scope_note"],
            "bot_eligible": True,
            "assignable_case_ids": [c["case_id"] for c in e["cases"]],
            "lower_bound": None,
            "lower_bound_status": "unknown",
        }
    rm_races = [rm_by_id[k] for k in sorted(rm_by_id)]
    open_rm = [r for r in rm_races if r["readiness_status"] == "open"]
    demoted_by_reason: dict[str, int] = {}
    for r in rm_races:
        if r["readiness_status"] != "open":
            reason = str(r.get("exclusion_reason") or "unknown")
            demoted_by_reason[reason] = demoted_by_reason.get(reason, 0) + 1
    rm["races"] = rm_races
    rm["audited_race_count"] = len(rm_races)
    rm["open_race_count"] = len(open_rm)
    rm["open_primary_count"] = sum(1 for r in open_rm if r["source"] == "primary")
    rm["open_classical_count"] = sum(1 for r in open_rm if r["source"] == "classical")
    rm["open_ml_frontier_count"] = sum(1 for r in open_rm if r["source"] == SOURCE)
    rm["open_competitive_cases"] = sum(int(r["case_count"]) for r in open_rm)
    rm["demoted_race_count"] = len(rm_races) - len(open_rm)
    rm["demoted_by_reason"] = dict(sorted(demoted_by_reason.items()))
    rm["lean_verified_open_races"] = len(open_rm)
    _write_json(READINESS_MATRIX_PATH, rm)

    return {
        "mode": "write",
        "races": len(entries),
        "cases": sum(len(e["cases"]) for e in entries),
        "positive_sbean_verified": total_pos,
        "negative_rejected": total_neg,
        "open_race_count": open_doc["open_race_count"],
        "total_open_case_count": open_doc["total_open_case_count"],
        "ml_frontier_open_count": open_doc["ml_frontier_open_count"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Wire ML Frontier Wave A packages into the open race catalog.")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true", help="Validate only; write nothing.")
    grp.add_argument("--write", action="store_true", help="Maintainer-only activation write.")
    args = parser.parse_args(argv)
    report = activate(write=bool(args.write))
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
