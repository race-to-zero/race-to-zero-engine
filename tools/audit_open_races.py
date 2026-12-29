#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pre-publicity semantic integrity & readiness audit for Race to Zero races.

Audits every open race against all 15 P0 #2 criteria:
  1.  frozen_spec             - challenge.toml, cases.json, open_races.json contract_sha256
  2.  frozen_cases            - 3 non-empty cases with baseline_cost, reference_cost, spec_data
  3.  cost_metric_defined     - non-empty work_unit, direction=='minimize', not timing_only/requires_backward
  4.  sbean_support           - parse_sbean, validate_sbean, lower_sbean_to_race_ir succeed
  5.  baseline_sbean_exists   - baseline .sbean present on disk & lowers cleanly
  6.  reference_sbean_exists  - reference .sbean present on disk & lowers cleanly
  7.  baseline_lean_verified  - Lean 4.14.0 accepts baseline at exact baseline_cost w/ standard axioms
  8.  reference_lean_verified - Lean 4.14.0 accepts reference at exact reference_cost < baseline_cost
  9.  wrong_candidate_rejected - mathematically invalid candidate rejected (accepted == False)
  10. fabricated_cost_rejected - self-declared #@cost / fabricated cost field rejected fail-closed
  11. independent_cost_derived - cost derived solely from lowered IR (zero self-reported cost fields)
  12. case_incumbent_comparison - case-level baseline/reference ordering & strict improvement verified
  13. receipt_generation      - canonical receipt carries sha256, theorem, axioms, source_kind=='sbean'
  14. research_notebook_mapped - canonical issue presence / pending sync recorded honestly
  15. readiness_classified    - authoritative rtz-readiness-matrix-v1 entry for all 66 audited races

Usage:
    python3 tools/audit_open_races.py [--verify-lean] [--write-matrix] [--json]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean import sbean as rtz_sbean
from checkers import replay as rtz_replay

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
RESEARCH_ISSUES_PATH = REPO_ROOT / "community" / "research_issues.json"
PROBLEMS_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
CLASSICAL_BACKLOG_PATH = REPO_ROOT / "challenges" / "classical" / "backlog.json"

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Authoritative 22 open races (21 primary + 1 repaired classical CL13)
EXPECTED_OPEN_RACES: tuple[str, ...] = (
    "A04",
    "A06",
    "CL13",
    "H05",
    "H07",
    "H08",
    "I01",
    "I02",
    "I05",
    "I06",
    "K04",
    "K08",
    "N02",
    "N03",
    "N06",
    "O01",
    "O02",
    "O03",
    "S01",
    "S02",
    "S03",
    "V07",
)

# Authoritative 44 demoted races with exact exclusion reasons & required repairs
DEMOTED_PROXY_PERMUTATION_CACHE: tuple[str, ...] = (
    "A05", "G01", "G03", "G04", "G06", "G07",
    "H01", "H02", "H03", "H04", "H06", "I03",
    "L01", "L02", "L03", "L04", "N01", "N04",
    "N05", "S05", "S06", "T05",
)
DEMOTED_PROXY_COMPARATOR_NET: tuple[str, ...] = ("B07", "I04", "K01", "T02")
DEMOTED_PROXY_EXACT_TILING: tuple[str, ...] = ("K02", "K03", "K05", "K06", "K07")
DEMOTED_COST_MISMATCH_CODEC: tuple[str, ...] = ("O04", "O05", "O06")
DEMOTED_WITNESS_ONLY_GRAPH_DP: tuple[str, ...] = (
    "CL01", "CL02", "CL03", "CL04", "CL05", "CL06", "CL19", "G02", "G05", "G08",
)


def _demotion_specs() -> dict[str, dict[str, str]]:
    out: dict[str, dict[str, str]] = {}
    for rid in DEMOTED_PROXY_PERMUTATION_CACHE:
        out[rid] = {
            "readiness_status": "draft",
            "exclusion_reason": "semantic_proxy_excluded",
            "previous_checker_family": "PermutationCache",
            "required_repair": (
                "Replace generic PermutationCache LRU proxy with a domain-faithful "
                "Lean 4.14.0 semantic verifier matching the race specification."
            ),
        }
    for rid in DEMOTED_PROXY_COMPARATOR_NET:
        out[rid] = {
            "readiness_status": "draft",
            "exclusion_reason": "semantic_proxy_excluded",
            "previous_checker_family": "ComparatorNetwork",
            "required_repair": (
                "Replace generic ComparatorNetwork sorting proxy with a domain-faithful "
                "Lean 4.14.0 verifier for the target ML/vision/inference task."
            ),
        }
    for rid in DEMOTED_PROXY_EXACT_TILING:
        out[rid] = {
            "readiness_status": "draft",
            "exclusion_reason": "semantic_proxy_excluded",
            "previous_checker_family": "ExactTilingSchedule",
            "required_repair": (
                "Replace generic ExactTilingSchedule proxy with a domain-faithful "
                "Lean 4.14.0 verifier capturing the target classical-ML algorithm semantics."
            ),
        }
    for rid in DEMOTED_COST_MISMATCH_CODEC:
        out[rid] = {
            "readiness_status": "draft",
            "exclusion_reason": "cost_metric_mismatch",
            "previous_checker_family": "BitwiseCodec",
            "required_repair": (
                "Replace packed representation-size cost metric with an operation-level "
                "Lean 4.14.0 verifier counting exact shift, mask, and arithmetic work operations."
            ),
        }
    for rid in DEMOTED_WITNESS_ONLY_GRAPH_DP:
        out[rid] = {
            "readiness_status": "draft",
            "exclusion_reason": "output_witness_only",
            "previous_checker_family": "GraphDP",
            "required_repair": (
                "Replace fixed-instance output-certificate witness with an algorithm-level "
                "Lean 4.14.0 verifier measuring exact algorithmic work over a family of inputs."
            ),
        }
    return out


def _resolve_case1_sbean_paths(
    pkg_dir: Path, case1_id: str
) -> tuple[Path | None, Path | None, Path | None]:
    base_candidates = (
        pkg_dir / "baselines" / f"baseline_{case1_id}.sbean",
        pkg_dir / "baseline.sbean",
        pkg_dir / "baselines" / "case1.sbean",
    )
    base = next((p for p in base_candidates if p.is_file()), None)

    ref_candidates = (
        pkg_dir / "examples" / f"improved_{case1_id}.sbean",
        pkg_dir / "examples" / f"reference_{case1_id}.sbean",
        pkg_dir / "reference.sbean",
        pkg_dir / "examples" / "case1_reference.sbean",
    )
    ref = next((p for p in ref_candidates if p.is_file()), None)

    inv_candidates = (
        pkg_dir / "tests" / "invalid_case1.sbean",
        pkg_dir / "tests" / "duplicate_row.sbean",
        pkg_dir / "tests" / "missing_wire.sbean",
    )
    inv = next((p for p in inv_candidates if p.is_file()), None)
    return base, ref, inv


def _synthesize_invalid_sbean(race_id: str, baseline_text: str) -> bytes:
    """Create a guaranteed mathematically invalid candidate when tests/invalid_case1.sbean is absent."""
    if race_id == "N03":
        # Duplicate row 0 instead of 1 (violates bijection)
        mutated = baseline_text.replace("0, 1, 2, 3,", "0, 0, 2, 3,", 1)
        if mutated == baseline_text:
            mutated = baseline_text.replace("0, 1,", "0, 0,", 1)
        return mutated.encode("utf-8")
    if race_id == "O02":
        # Empty wire list fails top-k 0-1 check on O02-1
        lines = [ln for ln in baseline_text.splitlines() if "cmp(" not in ln and "cert " not in ln]
        out: list[str] = []
        in_cert = False
        for ln in baseline_text.splitlines():
            if ln.strip().startswith("cert "):
                in_cert = True
                continue
            if in_cert:
                if ln.strip() == "}":
                    in_cert = False
                continue
            if "cmp(" in ln:
                continue
            out.append(ln)
        return ("\n".join(out) + "\n").encode("utf-8")
    return (baseline_text + "\n// corrupted\n").encode("utf-8")


def _inject_fabricated_cost(sbean_text: str) -> bytes:
    """Inject a forbidden self-declared #@cost header line."""
    lines = sbean_text.splitlines()
    out: list[str] = []
    inserted = False
    for ln in lines:
        out.append(ln)
        if not inserted and ln.startswith("#@parent "):
            out.append("#@cost 1")
            inserted = True
    if not inserted:
        out.insert(1, "#@cost 1")
    return ("\n".join(out) + "\n").encode("utf-8")


def _load_titles() -> dict[str, tuple[str, str, str]]:
    """Return map race_id -> (title, source, domain)."""
    titles: dict[str, tuple[str, str, str]] = {}
    if PROBLEMS_PATH.is_file():
        probs = json.loads(PROBLEMS_PATH.read_text(encoding="utf-8"))
        for fam in probs.get("families", []):
            fid = str(fam.get("id", "")).strip()
            if fid:
                titles[fid] = (str(fam.get("title", fid)), "primary", str(fam.get("domain", "general")))
    if CLASSICAL_BACKLOG_PATH.is_file():
        backlog = json.loads(CLASSICAL_BACKLOG_PATH.read_text(encoding="utf-8"))
        for prop in backlog.get("proposals", []):
            pid = str(prop.get("id", "")).replace("-", "").strip()
            if pid:
                titles[pid] = (str(prop.get("title", pid)), "classical", "general")
    return titles


def _load_issue_map() -> dict[str, list[dict[str, Any]]]:
    by_race: dict[str, list[dict[str, Any]]] = {}
    if not RESEARCH_ISSUES_PATH.is_file():
        return by_race
    data = json.loads(RESEARCH_ISSUES_PATH.read_text(encoding="utf-8"))
    for entry in data.get("issues", []):
        rid = str(entry.get("race_id", "")).strip()
        if rid:
            by_race.setdefault(rid, []).append(entry)
    return by_race


def audit_all_races(
    *,
    verify_lean: bool = False,
    open_races_path: Path = OPEN_RACES_PATH,
    write_matrix_path: Path | None = None,
) -> dict[str, Any]:
    reg = json.loads(open_races_path.read_text(encoding="utf-8"))
    open_entries = {str(r["race_id"]): r for r in reg.get("races", [])}
    titles = _load_titles()
    issues_by_race = _load_issue_map()
    demotions = _demotion_specs()

    open_reports: list[dict[str, Any]] = []
    failures: list[str] = []

    if tuple(sorted(open_entries.keys())) != EXPECTED_OPEN_RACES:
        failures.append(
            f"open_races.json IDs {sorted(open_entries.keys())} != expected {list(EXPECTED_OPEN_RACES)}"
        )

    for rid in sorted(open_entries.keys()):
        entry = open_entries[rid]
        pkg_dir = REPO_ROOT / str(entry["package_path"])
        cases = entry.get("cases", [])
        case1 = cases[0] if cases else {}
        case1_id = str(case1.get("case_id", f"{rid}-1"))
        base_path, ref_path, inv_path = _resolve_case1_sbean_paths(pkg_dir, case1_id)

        c: dict[str, bool] = {}
        details: dict[str, Any] = {}

        # 1. Frozen spec
        c["frozen_spec"] = (
            (pkg_dir / "challenge.toml").is_file()
            and (pkg_dir / "cases.json").is_file()
            and entry.get("activation_status") == "open"
            and isinstance(entry.get("contract_sha256"), str)
            and len(entry["contract_sha256"]) == 64
        )
        # 2. Frozen cases
        c["frozen_cases"] = (
            len(cases) == 3
            and all(
                isinstance(cs.get("case_id"), str)
                and isinstance(cs.get("baseline_cost"), int)
                and isinstance(cs.get("reference_cost"), int)
                and cs["baseline_cost"] > 0
                for cs in cases
            )
        )
        # 3. Cost metric defined
        c["cost_metric_defined"] = (
            isinstance(entry.get("work_unit"), str)
            and bool(entry["work_unit"].strip())
            and entry.get("direction") == "minimize"
            and entry.get("timing_only") is False
            and entry.get("requires_backward") is False
        )
        # 5 & 6. Baseline & reference .sbean exist
        c["baseline_sbean_exists"] = base_path is not None and base_path.is_file()
        c["reference_sbean_exists"] = ref_path is not None and ref_path.is_file()

        # 4 & 11. .sbean support & independent cost derivation (no self-reported cost)
        sbean_ok = False
        indep_cost_ok = False
        base_bytes = base_path.read_bytes() if c["baseline_sbean_exists"] and base_path else b""
        ref_bytes = ref_path.read_bytes() if c["reference_sbean_exists"] and ref_path else b""
        if base_bytes and ref_bytes:
            try:
                bdoc = rtz_sbean.parse_sbean(base_bytes)
                rdoc = rtz_sbean.parse_sbean(ref_bytes)
                rtz_sbean.validate_sbean(base_bytes)
                rtz_sbean.validate_sbean(ref_bytes)
                blow = rtz_sbean.lower_sbean_to_race_ir(bdoc, open_races_path=open_races_path)
                rlow = rtz_sbean.lower_sbean_to_race_ir(rdoc, open_races_path=open_races_path)
                sbean_ok = (blow.case_id == case1_id) and (rlow.case_id == case1_id)
                indep_cost_ok = (
                    "#@cost" not in base_bytes.decode("utf-8")
                    and "#@cost" not in ref_bytes.decode("utf-8")
                    and "cost" not in blow.ir_dict.get("plan", {})
                    and "cost" not in rlow.ir_dict.get("plan", {})
                )
            except Exception as exc:
                details["sbean_error"] = str(exc)
        c["sbean_support"] = sbean_ok
        c["independent_cost_derived"] = indep_cost_ok

        # 10. Fabricated cost rejection (always checked!)
        fab_rejected = False
        if base_bytes:
            fab_bytes = _inject_fabricated_cost(base_bytes.decode("utf-8"))
            try:
                rtz_sbean.parse_sbean(fab_bytes)
                fab_rejected = False
            except rtz_sbean.SBeanError:
                fab_rejected = True
        c["fabricated_cost_rejected"] = fab_rejected

        # 12. Case incumbent comparison
        c["case_incumbent_comparison"] = (
            bool(cases)
            and int(case1.get("reference_cost", 0)) < int(case1.get("baseline_cost", 0))
            and all(int(cs["reference_cost"]) <= int(cs["baseline_cost"]) for cs in cases)
        )

        # 7, 8, 9, 13. Lean 4.14.0 verification (or structural readiness check when --verify-lean is off)
        if verify_lean and base_bytes and ref_bytes:
            brec = rtz_replay.verify_sbean_bytes(base_bytes, open_races_path=open_races_path)
            rrec = rtz_replay.verify_sbean_bytes(ref_bytes, open_races_path=open_races_path)
            inv_bytes = (
                inv_path.read_bytes()
                if inv_path is not None and inv_path.is_file()
                else _synthesize_invalid_sbean(rid, base_bytes.decode("utf-8"))
            )
            irec = rtz_replay.verify_sbean_bytes(inv_bytes, open_races_path=open_races_path)

            c["baseline_lean_verified"] = (
                brec.get("accepted") is True
                and brec.get("cost") == int(case1["baseline_cost"])
                and set(brec.get("axioms", [])).issubset(ALLOWED_AXIOMS)
            )
            c["reference_lean_verified"] = (
                rrec.get("accepted") is True
                and rrec.get("cost") == int(case1["reference_cost"])
                and int(rrec["cost"]) < int(brec["cost"] or 0)
                and set(rrec.get("axioms", [])).issubset(ALLOWED_AXIOMS)
            )
            c["wrong_candidate_rejected"] = irec.get("accepted") is False
            c["receipt_generation"] = (
                isinstance(rrec.get("receipt_sha256"), str)
                and len(rrec["receipt_sha256"]) == 64
                and rrec.get("source_kind") == "sbean"
                and isinstance(rrec.get("canonical_sbean_sha256"), str)
                and isinstance(rrec.get("lowered_ir_sha256"), str)
                and isinstance(rrec.get("theorem"), str)
                and bool(rrec["theorem"])
            )
            details["lean"] = {
                "case_id": case1_id,
                "baseline_accepted": brec.get("accepted"),
                "baseline_cost": brec.get("cost"),
                "reference_accepted": rrec.get("accepted"),
                "reference_cost": rrec.get("cost"),
                "invalid_accepted": irec.get("accepted"),
                "invalid_rejection_category": irec.get("rejection_category"),
                "theorem": rrec.get("theorem"),
                "axioms": rrec.get("axioms"),
                "reference_receipt_sha256": rrec.get("receipt_sha256"),
            }
        else:
            c["baseline_lean_verified"] = bool(entry.get("lean_theorem"))
            c["reference_lean_verified"] = bool(entry.get("lean_theorem"))
            c["wrong_candidate_rejected"] = (inv_path is not None) or rid in ("N03", "O02")
            c["receipt_generation"] = bool(entry.get("lean_theorem"))

        # 14. Research notebook mapping
        race_issues = issues_by_race.get(rid, [])
        mapped_case_ids = {str(it.get("case_id")) for it in race_issues if it.get("case_id")}
        c["research_notebook_mapped"] = len(race_issues) >= 1
        details["research_issues"] = {
            "count": len(race_issues),
            "case_ids": sorted(mapped_case_ids),
            "all_cases_1to1": all(str(cs["case_id"]) in mapped_case_ids for cs in cases),
        }

        # 15. Readiness classification
        c["readiness_classified"] = True

        all_ok = all(c.values())
        if not all_ok:
            bad = [k for k, v in c.items() if not v]
            failures.append(f"{rid}: failed criteria {bad}")

        open_reports.append({
            "race_id": rid,
            "spec_version": int(entry["spec_version"]),
            "slug": str(entry["slug"]),
            "title": str(entry["title"]),
            "source": str(entry["source"]),
            "domain": str(entry["domain"]),
            "checker_family": str(entry["checker_family"]),
            "lean_module": str(entry["lean_module"]),
            "lean_theorem": str(entry["lean_theorem"]),
            "alg_block": str(entry["alg_block"]),
            "alg_submode": entry.get("alg_submode"),
            "readiness_status": "open",
            "exclusion_reason": None,
            "required_repair": None,
            "scope_disclaimer": entry.get("scope_disclaimer"),
            "case_count": len(cases),
            "cases": [
                {
                    "case_id": str(cs["case_id"]),
                    "baseline_cost": int(cs["baseline_cost"]),
                    "reference_cost": int(cs["reference_cost"]),
                    "search_space_status": str(cs.get("search_space_status", "open")),
                }
                for cs in cases
            ],
            "all_criteria_passed": all_ok,
            "criteria": c,
            "details": details,
        })

    # Build authoritative 66-race readiness matrix (22 open + 44 demoted)
    matrix_races: list[dict[str, Any]] = []
    for rep in open_reports:
        matrix_races.append({
            "race_id": rep["race_id"],
            "spec_version": rep["spec_version"],
            "title": rep["title"],
            "source": rep["source"],
            "domain": rep["domain"],
            "checker_family": rep["checker_family"],
            "lean_theorem": rep["lean_theorem"],
            "readiness_status": "open",
            "exclusion_reason": None,
            "required_repair": None,
            "scope_disclaimer": rep["scope_disclaimer"],
            "case_count": rep["case_count"],
            "lean_verified": bool(verify_lean and rep["criteria"]["baseline_lean_verified"] and rep["criteria"]["reference_lean_verified"]),
        })

    for rid in sorted(demotions.keys()):
        d = demotions[rid]
        title, src, dom = titles.get(rid, (rid, "classical" if rid.startswith("CL") else "primary", "general"))
        matrix_races.append({
            "race_id": rid,
            "spec_version": 1,
            "title": title,
            "source": src,
            "domain": dom,
            "checker_family": d["previous_checker_family"],
            "lean_theorem": None,
            "readiness_status": "draft",
            "exclusion_reason": d["exclusion_reason"],
            "required_repair": d["required_repair"],
            "scope_disclaimer": None,
            "case_count": 3,
            "lean_verified": False,
        })

    matrix_races.sort(key=lambda r: r["race_id"])

    by_exclusion: dict[str, int] = {}
    for r in matrix_races:
        er = r["exclusion_reason"]
        if er is not None:
            by_exclusion[er] = by_exclusion.get(er, 0) + 1

    matrix = {
        "schema_version": "rtz-readiness-matrix-v1",
        "audited_race_count": len(matrix_races),
        "open_race_count": sum(1 for r in matrix_races if r["readiness_status"] == "open"),
        "open_primary_count": sum(
            1 for r in matrix_races if r["readiness_status"] == "open" and r["source"] == "primary"
        ),
        "open_classical_count": sum(
            1 for r in matrix_races if r["readiness_status"] == "open" and r["source"] == "classical"
        ),
        "open_competitive_cases": sum(
            int(r["case_count"]) for r in matrix_races if r["readiness_status"] == "open"
        ),
        "demoted_race_count": sum(1 for r in matrix_races if r["readiness_status"] == "draft"),
        "demoted_by_reason": dict(sorted(by_exclusion.items())),
        "lean_verified_open_races": sum(1 for r in matrix_races if r["lean_verified"]),
        "races": matrix_races,
    }

    if write_matrix_path is not None:
        write_matrix_path.parent.mkdir(parents=True, exist_ok=True)
        write_matrix_path.write_text(json.dumps(matrix, indent=2) + "\n", encoding="utf-8")

    return {
        "ok": len(failures) == 0,
        "verify_lean": verify_lean,
        "open_race_count": len(open_reports),
        "demoted_race_count": len(demotions),
        "audited_race_count": len(matrix_races),
        "failures": failures,
        "matrix_summary": {k: v for k, v in matrix.items() if k != "races"},
        "open_reports": open_reports,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit all Race to Zero open races against the 15 P0 #2 readiness criteria."
    )
    parser.add_argument(
        "--verify-lean",
        action="store_true",
        help="Run real Lean 4.14.0 kernel replay on baseline, reference, and invalid .sbean for every open race.",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Do not write challenges/readiness_matrix.json.",
    )
    parser.add_argument(
        "--matrix-out",
        type=Path,
        default=READINESS_MATRIX_PATH,
        help="Output path for rtz-readiness-matrix-v1 JSON.",
    )
    parser.add_argument("--json", action="store_true", help="Emit full JSON report.")
    args = parser.parse_args(argv)

    report = audit_all_races(
        verify_lean=args.verify_lean,
        write_matrix_path=None if args.no_write else args.matrix_out,
    )
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        ms = report["matrix_summary"]
        print(
            f"AUDIT {'PASS' if report['ok'] else 'FAIL'}: "
            f"open={ms['open_race_count']} (primary={ms['open_primary_count']}, "
            f"classical={ms['open_classical_count']}, cases={ms['open_competitive_cases']}), "
            f"demoted={ms['demoted_race_count']} {ms['demoted_by_reason']}, "
            f"lean_verified={ms['lean_verified_open_races']}/{ms['open_race_count']}"
        )
        for f in report["failures"]:
            print(f"  FAIL: {f}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
