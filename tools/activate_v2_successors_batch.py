#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Maintainer activation wiring for ML130/ML131 v1 + 7 new hard v2 successors.

Activates 9 Lean 4.14.0-verified ML Frontier packages (27 competitive cases):
  - Gen III Batch 3 (2 new families, +6 cases):
      ML130 v1 (FusionRematDAG -- DiT multi-step feature-reuse DAG)
      ML131 v1 (FusionRematDAG -- Multimodal vision-audio-text SRAM fusion DAG)
    Note: ML132 v1 is intentionally NOT activated (evidence_record.json
    disposition='regression_benchmark_do_not_activate_as_open_search').
  - 7 genuinely new hard v2 successors to PROVEN_OPTIMAL v1 races (+21 active cases;
    all frozen v1 directories remain 100% untouched for historical evidence):
      ML013 v2 (PolyDAGApprox / spectral_filter)
      ML025 v2 (DynamicMaskCover)
      ML026 v2 (DynamicMaskCover)
      ML029 v2 (PolyDAGApprox / smooth_clip)
      ML051 v2 (FusionRematDAG)
      ML064 v2 (PolyDAGApprox / inv_sqrt)
      ML105 v2 (DynamicMaskCover)

Also writes `challenges/successors_release_entries.json` containing solely the
9 newly activated `open_races.json` entries for conflict-free cross-branch merges.

Usage:
    python3 -m tools.activate_v2_successors_batch --check
    python3 -m tools.activate_v2_successors_batch --write
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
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
PORTFOLIO_PATH = REPO_ROOT / "challenges" / "ml_frontier_gen3_portfolio.json"
CAP_MATRIX_PATH = REPO_ROOT / "docs" / "VERIFIER_CAPABILITY_MATRIX.json"
PROPOSALS_PATH = REPO_ROOT / "challenges" / "successors" / "proposals.json"
RELEASE_ENTRIES_PATH = REPO_ROOT / "challenges" / "successors_release_entries.json"

TARGET_SPECS: tuple[tuple[str, int], ...] = (
    ("ML013", 2),
    ("ML025", 2),
    ("ML026", 2),
    ("ML029", 2),
    ("ML051", 2),
    ("ML064", 2),
    ("ML105", 2),
    ("ML130", 1),
    ("ML131", 1),
)

DOMAIN_LABELS: dict[str, str] = {
    "attention_kv_cache": "Attention & KV Cache",
    "kv_cache_serving": "KV-Cache & Prefix Serving",
    "matrix_mult_linalg": "Matrix Multiplication & Linear Algebra",
    "training_megakernels": "Transformer Training & AD",
    "diffusion_multimodal": "Diffusion & Multimodal",
}

FOUNDER_UID = 39216971
ACTIVATED_UTC = "2027-01-02T12:15:00Z"
SOURCE = "ml_frontier"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, doc: Any) -> None:
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _flip_toml_open(raw: str) -> str:
    out = re.sub(r'^activation_status\s*=\s*"[^"]*"', 'activation_status = "open"', raw, count=1, flags=re.M)
    out = re.sub(r'^lifecycle_state\s*=\s*"[^"]*"', 'lifecycle_state = "open"', out, count=1, flags=re.M)
    out = re.sub(r"^blockers\s*=\s*\[[^\]]*\]", "blockers = []", out, count=1, flags=re.M)
    return out


def _flip_readme_open(raw: str) -> str:
    return re.sub(
        r"^- \*\*Status:\*\* `review` / `draft` .*$",
        "- **Status:** `open` / `open` (live in `open_races.json`)",
        raw,
        count=1,
        flags=re.M,
    )


def _flip_agent_txt_open(raw: str) -> str:
    out = re.sub(
        r"^status:\s*review\b.*$",
        "status: open (live in open_races.json)",
        raw,
        count=1,
        flags=re.M,
    )
    out = re.sub(
        r"^  Note:\s*this package is staged.*$",
        "  Open for submissions via race-to-zero/open-algorithm-agents.",
        out,
        count=1,
        flags=re.M,
    )
    return out


def _build_open_entry(
    rid: str,
    spec_version: int,
    portfolio_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    ver = f"v{spec_version}"
    pkg_dir = REPO_ROOT / "challenges" / rid / ver
    cases_doc = _load_json(pkg_dir / "cases.json")
    toml_doc = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
    ev_doc = _load_json(pkg_dir / "evidence_record.json")
    pf = portfolio_by_id.get(rid) or {}

    if cases_doc.get("race_id") != rid or int(cases_doc.get("spec_version", 0)) != spec_version:
        raise RuntimeError(f"{rid} {ver}: cases.json identity mismatch.")
    cases = cases_doc["cases"]
    if len(cases) != 3:
        raise RuntimeError(f"{rid} {ver}: expected 3 cases, got {len(cases)}.")
    for c in cases:
        if int(c["reference_cost"]) >= int(c["baseline_cost"]):
            raise RuntimeError(f"{rid} {c['case_id']}: reference must be strictly below baseline.")

    lv = ev_doc.get("lean_verification") or {}
    rec = ev_doc.get("recorded_checks") or {}
    if not rec.get("proof_replayed_ok"):
        raise RuntimeError(f"{rid} {ver}: evidence_record.json lacks proof_replayed_ok=true.")
    if not lv.get("negative_fixture_rejected"):
        raise RuntimeError(f"{rid} {ver}: evidence_record.json lacks negative_fixture_rejected=true.")
    extra_axioms = set(lv.get("axioms") or []) - STANDARD_AXIOMS
    if extra_axioms:
        raise RuntimeError(f"{rid} {ver}: forbidden axioms: {sorted(extra_axioms)}")
    for vc in lv.get("verified_cases") or []:
        for key in ("baseline_axioms", "reference_axioms"):
            cex = set(vc.get(key) or []) - STANDARD_AXIOMS
            if cex:
                raise RuntimeError(f"{rid} {vc.get('case_id')}: forbidden axioms in {key}: {sorted(cex)}")

    ml_meta = cases_doc.get("ml_frontier") or {}
    dom_key = str(ml_meta.get("domain_key") or toml_doc.get("family") or "")
    scope_disc = str(cases_doc.get("scope_disclaimer") or "").strip() or None
    entry: dict[str, Any] = {
        "race_id": rid,
        "slug": f"{rid.lower()}-{ver}",
        "version": ver,
        "spec_version": spec_version,
        "title": str(toml_doc["title"]),
        "source": SOURCE,
        "domain": "ml",
        "family": DOMAIN_LABELS.get(dom_key, dom_key),
        "package_path": f"challenges/{rid}/{ver}",
        "activation_status": "open",
        "lifecycle_state": "open",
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
        "summary": str(pf.get("mathematical_spec") or toml_doc["spec"]["task"]),
        "scope_disclaimer": scope_disc,
        "contract_classification": str(cases_doc["contract_classification"]),
        "executable_scope_note": str(cases_doc["executable_scope_note"]),
        "ml_frontier": {
            "ml_id": rid,
            "generation": str(ml_meta.get("generation") or ("gen3_batch3" if spec_version == 1 else "v2_successor_batch")),
            "priority": str(ml_meta.get("priority") or "A"),
            "wave": str(ml_meta.get("wave") or ("G3-3" if spec_version == 1 else "S2-v2")),
            "domain_key": dom_key,
            "impact_area": str(ml_meta.get("impact_area") or ""),
            "generator_digest": ml_meta.get("generator_digest"),
        },
        "baseline_total_cost": sum(int(c["baseline_cost"]) for c in cases),
        "reference_total_cost": sum(int(c["reference_cost"]) for c in cases),
        "headroom_status": "HEADROOM_UNKNOWN",
        "headroom_note": "Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.",
        "bot_eligible": True,
        "assignable_case_ids": [str(c["case_id"]) for c in cases],
        "lower_bound": None,
        "lower_bound_status": "unknown",
        "optimality_gap_pct": None,
        "lower_bound_axioms": [],
        "lower_bound_replay_command": None,
        "cases": [
            {
                "case_id": str(c["case_id"]),
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "search_space_status": "open",
                "lifecycle_state": "open",
                "headroom_status": "HEADROOM_UNKNOWN",
                "bot_eligible": True,
                "lower_bound": None,
                "lower_bound_status": "unknown",
                "spec_data": c["spec_data"],
                **({"difficulty": c["difficulty"]} if c.get("difficulty") else {}),
                **({"difficulty_tier": c["difficulty_tier"]} if c.get("difficulty_tier") else {}),
                **({"shape": c["shape"]} if c.get("shape") else {}),
            }
            for c in cases
        ],
    }
    if spec_version > 1:
        entry["supersedes_version"] = spec_version - 1
    return entry


def _verify_entry(entry: dict[str, Any], *, open_races_path: Path) -> tuple[int, int]:
    pkg_dir = REPO_ROOT / entry["package_path"]
    validate_challenge_package(pkg_dir)
    ev_doc = _load_json(pkg_dir / "evidence_record.json")
    lv = ev_doc.get("lean_verification") or {}
    ev_by_case = {str(x["case_id"]): x for x in (lv.get("verified_cases") or [])}

    pos = 0
    for c in entry["cases"]:
        cid = c["case_id"]
        ev_c = ev_by_case.get(cid)
        if not ev_c:
            raise RuntimeError(f"{cid}: missing from evidence_record.json verified_cases.")
        for label, sf in (
            ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
            ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
        ):
            raw = sf.read_text(encoding="utf-8")
            sha = _sha256_text(raw)
            if sha != ev_c.get(f"{label}_sbean_sha256"):
                raise RuntimeError(f"{sf}: SHA-256 mismatch vs evidence_record.json ({sha}).")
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
    inv_sha = _sha256_text(raw_inv)
    expected_inv_sha = lv.get("negative_sbean_sha256")
    if expected_inv_sha and inv_sha != expected_inv_sha:
        raise RuntimeError(f"{inv}: negative SHA-256 mismatch vs evidence_record.json.")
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


def _merge_open_doc(entries: list[dict[str, Any]]) -> dict[str, Any]:
    open_doc = _load_json(OPEN_RACES_PATH)
    replace_ids = {e["race_id"] for e in entries}
    existing = [r for r in open_doc["races"] if r["race_id"] not in replace_ids]
    merged = sorted(existing + entries, key=lambda r: r["race_id"])
    by_cf: dict[str, int] = {}
    for r in merged:
        by_cf[r["checker_family"]] = by_cf.get(r["checker_family"], 0) + 1
    out = dict(open_doc)
    out["races"] = merged
    out["open_race_count"] = len(merged)
    out["primary_open_count"] = sum(1 for r in merged if r.get("source") == "primary")
    out["classical_open_count"] = sum(1 for r in merged if r.get("source") == "classical")
    out["ml_frontier_open_count"] = sum(1 for r in merged if r.get("source") == SOURCE)
    out["total_open_case_count"] = sum(len(r["cases"]) for r in merged)
    out["by_checker_family"] = dict(sorted(by_cf.items()))
    out["active_open_race_count"] = sum(1 for r in merged if r.get("lifecycle_state") != "optimal")
    out["solved_optimal_race_count"] = sum(1 for r in merged if r.get("lifecycle_state") == "optimal")
    out["formally_optimal_case_count"] = sum(
        1 for r in merged for c in (r.get("cases") or []) if c.get("headroom_status") == "PROVEN_OPTIMAL"
    )
    out["assignable_case_count"] = sum(
        1
        for r in merged
        for c in (r.get("cases") or [])
        if c.get("bot_eligible", True) and c.get("lifecycle_state") != "optimal"
    )
    return out


def activate(*, write: bool) -> dict[str, Any]:
    portfolio = _load_json(PORTFOLIO_PATH)
    portfolio_by_id = {str(f["id"]): f for f in portfolio["families"]}
    prov = _load_json(LICENCE_PROVENANCE_PATH)
    gm_set = set(prov["coverage_summary"]["families_citing_gm"])
    for rid, _ in TARGET_SPECS:
        if rid in gm_set:
            raise RuntimeError(f"Refusing to open gm-held family {rid}!")

    entries = [_build_open_entry(rid, ver, portfolio_by_id) for rid, ver in TARGET_SPECS]
    open_doc = _merge_open_doc(entries)
    total_pos = total_neg = 0
    with tempfile.TemporaryDirectory(prefix="rtz_v2_act_") as td:
        tmp_open = Path(td) / "open_races.json"
        _write_json(tmp_open, open_doc)
        for e in entries:
            p, n = _verify_entry(e, open_races_path=tmp_open)
            total_pos += p
            total_neg += n

    if not write:
        return {
            "mode": "check",
            "activated_races": [f"{e['race_id']} {e['version']}" for e in entries],
            "positive_sbean_verified": total_pos,
            "negative_rejected": total_neg,
            "projected_open_race_count": open_doc["open_race_count"],
            "projected_active_open_race_count": open_doc["active_open_race_count"],
            "projected_total_open_case_count": open_doc["total_open_case_count"],
            "projected_assignable_case_count": open_doc["assignable_case_count"],
        }

    for e in entries:
        pkg_dir = REPO_ROOT / e["package_path"]
        toml_path = pkg_dir / "challenge.toml"
        toml_path.write_text(_flip_toml_open(toml_path.read_text(encoding="utf-8")), encoding="utf-8")

        cases_path = pkg_dir / "cases.json"
        cases_doc = _load_json(cases_path)
        cases_doc["activation_status"] = "open"
        cases_doc["lifecycle_state"] = "open"
        cases_doc["bot_eligible"] = True
        cases_doc["assignable_case_ids"] = [str(c["case_id"]) for c in cases_doc.get("cases") or []]
        for c in cases_doc.get("cases") or []:
            c["search_space_status"] = "open"
            c["lifecycle_state"] = "open"
            c["bot_eligible"] = True
        _write_json(cases_path, cases_doc)

        ev_path = pkg_dir / "evidence_record.json"
        ev_doc = _load_json(ev_path)
        ev_doc["activation_status"] = "open"
        ev_doc["founder_activation"] = {
            "policy_mode": "bootstrap_founder_governed",
            "founder_github_user_id": FOUNDER_UID,
            "activated_utc": ACTIVATED_UTC,
        }
        _write_json(ev_path, ev_doc)

        readme_path = pkg_dir / "README.md"
        if readme_path.exists():
            readme_path.write_text(_flip_readme_open(readme_path.read_text(encoding="utf-8")), encoding="utf-8")

        agent_path = pkg_dir / "agent.txt"
        if agent_path.exists():
            agent_path.write_text(_flip_agent_txt_open(agent_path.read_text(encoding="utf-8")), encoding="utf-8")

    _write_json(OPEN_RACES_PATH, open_doc)
    _write_json(
        RELEASE_ENTRIES_PATH,
        {
            "schema_version": "rtz-open-races-delta-v1",
            "branch": "feat/release-7-staged-successors",
            "activated_utc": ACTIVATED_UTC,
            "entry_count": len(entries),
            "case_count": sum(len(e["cases"]) for e in entries),
            "skipped": [
                {
                    "race_id": "ML132",
                    "version": "v1",
                    "reason": "evidence_record.json disposition='regression_benchmark_do_not_activate_as_open_search' (all 3 cases already at candidate global optima).",
                }
            ],
            "entries": entries,
        },
    )

    existing_cr = {(str(s["race_id"]), int(s.get("spec_version", 1))): s for s in prov["clean_room_self_contained_specs"]}
    for e in entries:
        rid = e["race_id"]
        sv = int(e["spec_version"])
        ver = e["version"]
        existing_cr[(rid, sv)] = {
            "race_id": rid,
            "spec_version": sv,
            "package_path": f"challenges/{rid}/{ver}/",
            "licence": "Apache-2.0",
            "production_clearance": "cleared_clean_room_apache2",
            "code_imported": False,
            "test_data_imported": False,
            "gm_reciprocity_hold": False,
            "founder_github_user_id": FOUNDER_UID,
            "founder_activated_utc": ACTIVATED_UTC,
            "notes": (
                f"Clean-room Apache-2.0 ML Frontier {ver} specification verified in "
                f"{e['lean_module']} ({e['lean_theorem']}); zero upstream code or data imported; zero gm reciprocity hold."
            ),
        }
    prov["clean_room_self_contained_specs"] = [existing_cr[k] for k in sorted(existing_cr)]
    cov = prov.get("coverage_summary")
    if isinstance(cov, dict) and "clean_room_self_contained_specs_count" in cov:
        cov["clean_room_self_contained_specs_count"] = len(prov["clean_room_self_contained_specs"])
    _write_json(LICENCE_PROVENANCE_PATH, prov)

    rm = _load_json(READINESS_MATRIX_PATH)
    rm_by_id = {r["race_id"]: r for r in rm["races"]}
    for e in entries:
        rid = e["race_id"]
        rm_by_id[rid] = {
            "race_id": rid,
            "spec_version": int(e["spec_version"]),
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
    if "active_open_race_count" in rm:
        rm["active_open_race_count"] = sum(1 for r in open_rm if r.get("lifecycle_state") != "optimal")
    if "assignable_case_count" in rm:
        rm["assignable_case_count"] = sum(len(r.get("assignable_case_ids") or []) for r in open_rm)
    _write_json(READINESS_MATRIX_PATH, rm)

    for f in portfolio["families"]:
        if f.get("id") in ("ML130", "ML131"):
            f["status"] = "open_gen3_batch3"
            f["activated_utc"] = ACTIVATED_UTC
    portfolio["updated_utc"] = ACTIVATED_UTC
    _write_json(PORTFOLIO_PATH, portfolio)

    if CAP_MATRIX_PATH.exists():
        cm = _load_json(CAP_MATRIX_PATH)
        by_cf = open_doc["by_checker_family"]
        for fam in cm.get("live_lean_verifier_families") or []:
            cf = fam.get("family_name") or fam.get("family") or fam.get("checker_family")
            if cf in by_cf and "current_open_race_count" in fam:
                fam["current_open_race_count"] = by_cf[cf]
        summary = cm.get("summary") or {}
        if isinstance(summary, dict):
            summary["current_open_race_count"] = open_doc["open_race_count"]
            summary["ml_frontier_open_count"] = open_doc["ml_frontier_open_count"]
        _write_json(CAP_MATRIX_PATH, cm)

    if PROPOSALS_PATH.exists():
        prop = _load_json(PROPOSALS_PATH)
        if "reference_open_race_count" in prop:
            prop["reference_open_race_count"] = open_doc["open_race_count"]
            _write_json(PROPOSALS_PATH, prop)

    return {
        "mode": "write",
        "activated_races": [f"{e['race_id']} {e['version']}" for e in entries],
        "positive_sbean_verified": total_pos,
        "negative_rejected": total_neg,
        "open_race_count": open_doc["open_race_count"],
        "active_open_race_count": open_doc["active_open_race_count"],
        "solved_optimal_race_count": open_doc["solved_optimal_race_count"],
        "total_open_case_count": open_doc["total_open_case_count"],
        "assignable_case_count": open_doc["assignable_case_count"],
        "release_entries_path": str(RELEASE_ENTRIES_PATH.relative_to(REPO_ROOT)),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Activate ML130/131 v1 + 7 new hard v2 successors.")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--check", action="store_true")
    grp.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    print(json.dumps(activate(write=bool(args.write)), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
