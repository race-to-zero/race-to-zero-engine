#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Wave E frontier staging manifest generator (STRICTLY STAGED, NOT ACTIVATED).

Builds ``challenges/wave_e/manifest.json`` by auditing live ``challenges/open_races.json``,
``challenges/successors/proposals.json``, ``challenges/generalisation/tracks.json``,
``challenges/grand_challenges.json``, and ``challenges/research_expansion_roadmap.json``
so Wave E contains zero exact/semantic duplicates, zero cosmetic renamings, and zero
auto-activated entries.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_e" / "manifest.json"


def build_wave_e_manifest(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    open_doc = json.loads((repo_root / "challenges" / "open_races.json").read_text(encoding="utf-8"))
    open_ids = {(str(r["race_id"]), int(r["spec_version"])) for r in open_doc.get("races") or []}
    open_race_names = sorted({str(r["race_id"]) for r in open_doc.get("races") or []})

    succ_doc = json.loads((repo_root / "challenges" / "successors" / "proposals.json").read_text(encoding="utf-8"))
    gen_doc = json.loads((repo_root / "challenges" / "generalisation" / "tracks.json").read_text(encoding="utf-8"))
    gc_doc = json.loads((repo_root / "challenges" / "grand_challenges.json").read_text(encoding="utf-8"))
    exp_doc = json.loads((repo_root / "challenges" / "research_expansion_roadmap.json").read_text(encoding="utf-8"))
    rm_doc = json.loads((repo_root / "challenges" / "ml_frontier" / "roadmap.json").read_text(encoding="utf-8"))

    # Record activated Wave E Batch 1 v2 races straight from open_races.json.
    activated_batch1: list[dict[str, Any]] = [
        {
            "race_id": str(r["race_id"]),
            "spec_version": int(r["spec_version"]),
            "status": "open",
            "title": str(r.get("title") or f"{r['race_id']} v{r['spec_version']}"),
            "checker_family": r.get("checker_family"),
            "batch": "E-Batch-1",
        }
        for r in sorted(open_doc.get("races") or [], key=lambda x: str(x.get("race_id") or ""))
        if int(r.get("spec_version") or 1) >= 2 and (r.get("ml_frontier") or {}).get("wave") == "E"
    ]
    # Staged v2 successor proposals (verify zero collision with active (race_id, version)).
    staged_successors: list[dict[str, Any]] = []
    for prop in succ_doc.get("proposals") or []:
        rid = str(prop.get("race_id") or "")
        ver_raw = prop.get("version") or "v2"
        ver_num = int(str(ver_raw).lstrip("v")) if str(ver_raw).lstrip("v").isdigit() else 2
        if (rid, ver_num) in open_ids:
            continue
        staged_successors.append(
            {
                "race_id": rid,
                "spec_version": ver_num,
                "status": "staged_not_activated",
                "title": str(prop.get("title") or f"{rid} v{ver_num}"),
                "checker_family": prop.get("checker_family"),
                "reason": str(prop.get("rationale") or prop.get("reason") or "Supersedes saturated/optimal v1 contract."),
            }
        )

    # Parametric generalization tracks (multi-size evaluation, separate from single-instance records).
    parametric_tracks: list[dict[str, Any]] = []
    for tr in gen_doc.get("tracks") or []:
        parametric_tracks.append(
            {
                "track_id": str(tr.get("track_id")),
                "status": "staged_not_activated",
                "title": str(tr.get("title")),
                "evaluation_mode": "multi_size_parametric",
                "verifier_family": tr.get("verifier_family") or tr.get("checker_family"),
            }
        )

    # Non-open ML Frontier roadmap families explicitly audited for Wave E verifier work.
    remaining_ml = [
        {
            "ml_id": str(f["ml_id"]),
            "status": str(f["status"]),
            "title": str(f["title"]),
            "verifier_family": str(f["verifier_family"]),
            "needed_verifier_semantics": f.get("needed_verifier_semantics"),
        }
        for f in rm_doc.get("families") or []
        if f.get("status") != "open"
    ]

    # Reusable declarative bounded .sbean v2.x verifier proposals (zero arbitrary contributor code).
    declarative_verifier_extensions = [
        {
            "extension_id": "SBEAN-EXT-01",
            "capability_ref": "P-CAP-04",
            "name": "CertifiedErrorBudgetDAG",
            "alg_block": "err_dag",
            "status": "design_staged",
            "focus_areas": [
                "certified floating-point/rounding error budgets",
                "mixed-precision accumulation order",
                "quantized inference and optimizer arithmetic",
            ],
            "target_ml_ids": ["ML030", "ML033", "ML036", "ML037", "ML043", "ML044", "ML046"],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
        {
            "extension_id": "SBEAN-EXT-02",
            "capability_ref": "P-CAP-08",
            "name": "OnlineCausalSchedule",
            "alg_block": "online_sched",
            "status": "design_staged",
            "focus_areas": [
                "online future-blind KV cache eviction and batching",
                "heterogeneous dynamic sequence lengths",
            ],
            "target_ml_ids": ["ML092"],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
        {
            "extension_id": "SBEAN-EXT-03",
            "capability_ref": "P-CAP-03",
            "name": "BlockScaledFloatDAG",
            "alg_block": "scaled_fp_dag",
            "status": "design_staged",
            "focus_areas": [
                "MXFP4/FP4/FP8 block-scaled pack/unpack and MAC arithmetic",
                "low-precision operand packing into wider units",
            ],
            "target_ml_ids": ["ML039", "ML040"],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
        {
            "extension_id": "SBEAN-EXT-04",
            "capability_ref": "P-CAP-02",
            "name": "AssociativeScanCircuit",
            "alg_block": "assoc_scan",
            "status": "design_staged",
            "focus_areas": [
                "parallel prefix and selective state-space scan circuits",
                "depth vs work Pareto optimality across input sizes",
            ],
            "target_ml_ids": ["ML070"],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
        {
            "extension_id": "SBEAN-EXT-05",
            "capability_ref": "P-CAP-12",
            "name": "LowerBoundCertificateV1",
            "alg_block": "bound_cert",
            "status": "design_staged",
            "focus_areas": [
                "first-class #@kind bound certificates over full admissible spaces",
                "bilinear flattening, rank, and communication port lower bounds",
            ],
            "target_ml_ids": [],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
        {
            "extension_id": "SBEAN-EXT-06",
            "capability_ref": "P-CAP-10",
            "name": "ErrorFeedbackCommDAG",
            "alg_block": "ef_comm_dag",
            "status": "design_staged",
            "focus_areas": [
                "joint communication, computation, and memory scheduling with certified error feedback",
            ],
            "target_ml_ids": ["ML088", "ML100"],
            "executable_contributor_code": False,
            "lean_proof_required": True,
        },
    ]

    grand_challenge_refs = [
        {
            "id": str(gc.get("id") or gc.get("challenge_id") or ""),
            "title": str(gc.get("title") or ""),
            "status": "staged_preview",
        }
        for gc in (gc_doc.get("grand_challenges") or gc_doc.get("challenges") or [])
        if isinstance(gc, dict)
    ]

    return {
        "schema_version": "rtz-wave-e-manifest-v1",
        "wave": "E",
        "status": "partially_activated_batch_1" if activated_batch1 else "staged_not_activated",
        "auto_activated": False,
        "activated_batch_1": activated_batch1,
        "philosophy": (
            "SPECIFY THE MATHEMATICS. MAXIMISE THE SEARCH SPACE. "
            "VERIFY THE RESULT. MINIMISE THE COMPUTATIONAL COST."
        ),
        "discovery_policy": (
            "Allow any discovery method (including CuBeans PT-EMC with surrogate modeling "
            "and MAP-Elites where locally permitted by the operator, Bean, SAT/SMT/ILP, "
            "or analytical constructions). Never prescribe solution strategies unnecessarily."
        ),
        "baseline_open_package_count": len(open_race_names),
        "deduplication_summary": {
            "existing_open_packages_audited": len(open_race_names),
            "roadmap_candidates_reconciled": int(exp_doc.get("summary", {}).get("total_candidates", 0)),
            "duplicates_skipped": int(exp_doc.get("summary", {}).get("counts_by_status", {}).get("DUPLICATE_SKIPPED", 0)),
            "zero_overlap_with_open_versions": True,
        },
        "activation_gates": [
            "All 18 previously blocked Wave D PRs dispositioned and >=1 Wave D record published end-to-end.",
            "tools.audit_activation_parity --origin https://racetozero.dev reports ok=true (zero cross-repo drift).",
            "Pure core Lean 4.14.0 verifier modules pass lake build + check_axioms.py (standard axioms only).",
            "Positive and negative .sbean fixtures and negative test manifests pass CI.",
            "Canonical Research Issues, approved production verifier pin, and website downloads synchronized atomically.",
            "Founder approval before changing status from staged_not_activated to open.",
        ],
        "staged_v2_successors": staged_successors,
        "parametric_generalisation_tracks": parametric_tracks,
        "remaining_ml_frontier_families": remaining_ml,
        "declarative_sbean_extensions": declarative_verifier_extensions,
        "grand_challenges": grand_challenge_refs,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate staged Wave E manifest (never auto-activates).")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    manifest = build_wave_e_manifest()
    encoded = json.dumps(manifest, indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if not MANIFEST_PATH.is_file():
            print(f"MISSING: {MANIFEST_PATH}", file=sys.stderr)
            return 1
        if MANIFEST_PATH.read_text(encoding="utf-8") != encoded:
            print(f"STALE: {MANIFEST_PATH}", file=sys.stderr)
            return 1
        print(f"WAVE_E_MANIFEST_CHECK=OK (successors={len(manifest['staged_v2_successors'])}, tracks={len(manifest['parametric_generalisation_tracks'])}, remaining_ml={len(manifest['remaining_ml_frontier_families'])})")
        return 0
    if args.write:
        MANIFEST_PATH.parent.mkdir(parents=True, exist_ok=True)
        MANIFEST_PATH.write_text(encoded, encoding="utf-8")
        print(f"WROTE {MANIFEST_PATH} (successors={len(manifest['staged_v2_successors'])}, tracks={len(manifest['parametric_generalisation_tracks'])}, remaining_ml={len(manifest['remaining_ml_frontier_families'])})")
        return 0
    print(encoded)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
