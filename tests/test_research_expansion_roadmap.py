# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Validation tests for the multi-year research expansion manifests and roadmap."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import reconcile_research_expansion as rre

ROADMAP_PATH = REPO_ROOT / "challenges" / "research_expansion_roadmap.json"
GRAND_CHALLENGES_PATH = REPO_ROOT / "challenges" / "grand_challenges.json"
DOC_PATH = REPO_ROOT / "docs" / "LONG_TERM_RESEARCH_ROADMAP.md"

REQUIRED_CANDIDATE_FIELDS: tuple[str, ...] = (
    "canonical_id",
    "research_area_code",
    "research_area_label",
    "title",
    "mathematical_problem",
    "real_world_motivation",
    "existing_equivalent_or_related_race_ids",
    "primary_existing_race_id",
    "equivalence_class",
    "deduplication_code",
    "proposed_verifier_family",
    "current_sbean_compatibility",
    "required_extensions",
    "lean_verification_strategy",
    "strongest_baseline",
    "headroom_assessment",
    "security_considerations",
    "provenance_and_licensing",
    "literature_citations",
    "status",
    "release_blockers",
    "evidence_level_target",
    "is_wave_d",
    "wave_d_id",
    "grand_challenge_id",
)

REQUIRED_SBEAN_COMPAT_FIELDS: tuple[str, ...] = (
    "parser_support",
    "semantic_check",
    "lean_soundness",
    "lean_replay",
    "production_intake",
    "note",
)

EXPECTED_WAVE_D_IDS: tuple[str, ...] = (
    "ML013",
    "ML029",
    "ML038",
    "ML063",
    "ML064",
    "ML083",
    "ML084",
    "ML087",
    "ML089",
    "ML090",
    "ML091",
    "ML095",
    "ML096",
    "ML097",
    "ML098",
    "ML099",
    "AD01",
    "SP01",
)

EXPECTED_AREA_CODES: tuple[str, ...] = tuple(chr(c) for c in range(ord("A"), ord("R") + 1))

VALID_DEDUP_CODES: set[str] = set("ABCDEFGHI")

VALID_STATUSES: set[str] = {
    "RESEARCHED",
    "DUPLICATE_SKIPPED",
    "EXISTING_WORK_REUSED",
    "DESIGN_READY",
    "NEEDS_VERIFIER",
    "NEEDS_UPSTREAM_BEAN",
    "IMPLEMENTED",
    "TESTED",
    "FORMALLY_VERIFIED",
    "SECURITY_REVIEWED",
    "STAGED",
    "LIVE",
    "PROVEN_OPTIMAL",
}


class TestResearchExpansionRoadmap(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.roadmap = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
        cls.grand = json.loads(GRAND_CHALLENGES_PATH.read_text(encoding="utf-8"))
        cls.doc_text = DOC_PATH.read_text(encoding="utf-8")

    def test_deterministic_reproducibility_and_check_cli(self) -> None:
        r1, g1 = rre.build_manifests()
        r2, g2 = rre.build_manifests()
        self.assertEqual(rre._render_json(r1), rre._render_json(r2))
        self.assertEqual(rre._render_json(g1), rre._render_json(g2))
        self.assertEqual(ROADMAP_PATH.read_text(encoding="utf-8"), rre._render_json(r1))
        self.assertEqual(GRAND_CHALLENGES_PATH.read_text(encoding="utf-8"), rre._render_json(g1))

        proc = subprocess.run(
            [sys.executable, "-m", "tools.reconcile_research_expansion", "--check"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)

    def test_covers_all_18_research_areas_and_wave_d_ids(self) -> None:
        self.assertEqual(self.roadmap["schema_version"], "rtz-research-expansion-roadmap-v1")
        area_codes = tuple(a["code"] for a in self.roadmap["research_areas"])
        self.assertEqual(area_codes, EXPECTED_AREA_CODES)

        covered = {c["research_area_code"] for c in self.roadmap["candidates"]}
        self.assertEqual(covered, set(EXPECTED_AREA_CODES))

        wave_d_tracking = self.roadmap["wave_d_tracking"]
        self.assertEqual(set(wave_d_tracking.keys()), set(EXPECTED_WAVE_D_IDS))
        by_id = {c["canonical_id"]: c for c in self.roadmap["candidates"]}
        for wid in EXPECTED_WAVE_D_IDS:
            cid = wave_d_tracking[wid]
            self.assertIn(cid, by_id)
            self.assertTrue(by_id[cid]["is_wave_d"])
            self.assertEqual(by_id[cid]["wave_d_id"], wid)

    def test_zero_duplicate_canonical_ids_and_valid_enums(self) -> None:
        seen: set[str] = set()
        for c in self.roadmap["candidates"]:
            for field in REQUIRED_CANDIDATE_FIELDS:
                self.assertIn(field, c, msg=f"Missing {field} in {c.get('canonical_id')}")
            for field in REQUIRED_SBEAN_COMPAT_FIELDS:
                self.assertIn(
                    field,
                    c["current_sbean_compatibility"],
                    msg=f"Missing sbean compat {field} in {c['canonical_id']}",
                )
            cid = c["canonical_id"]
            self.assertNotIn(cid, seen, msg=f"Duplicate canonical_id: {cid}")
            seen.add(cid)

            self.assertIn(c["research_area_code"], EXPECTED_AREA_CODES)
            self.assertIn(c["deduplication_code"], VALID_DEDUP_CODES)
            self.assertIn(c["status"], VALID_STATUSES)
            self.assertIn(
                c["equivalence_class"],
                {"proven_equivalent", "constraint_variant", "heuristic_similar", "new_problem"},
            )
            self.assertIn(
                c["evidence_level_target"],
                {"instance_record", "generalisation_result", "parametric_theorem"},
            )
            self.assertIsInstance(c["existing_equivalent_or_related_race_ids"], list)
            self.assertIsInstance(c["required_extensions"], list)
            self.assertIsInstance(c["literature_citations"], list)
            self.assertIsInstance(c["release_blockers"], list)
            self.assertTrue(c["real_world_motivation"].strip())
            self.assertTrue(c["mathematical_problem"].strip())
            self.assertTrue(c["lean_verification_strategy"].strip())
            self.assertTrue(c["strongest_baseline"].strip())

        self.assertEqual(self.roadmap["summary"]["total_candidates"], len(seen))

    def test_all_non_open_ml_frontier_families_reconciled(self) -> None:
        ml_roadmap = json.loads(
            (REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json").read_text(encoding="utf-8")
        )
        non_open = {f["ml_id"] for f in ml_roadmap["families"] if f["status"] != "open"}
        candidate_ids = {c["canonical_id"] for c in self.roadmap["candidates"]}
        self.assertTrue(non_open.issubset(candidate_ids), msg=f"Missing: {sorted(non_open - candidate_ids)}")

    def test_grand_challenges_honestly_separate_published_vs_rtz_lean(self) -> None:
        self.assertEqual(self.grand["schema_version"], "rtz-grand-challenges-v1")
        gcs = {g["gc_id"]: g for g in self.grand["challenges"]}
        self.assertEqual(set(gcs.keys()), {"GC01", "GC02", "GC03", "GC04", "GC05"})

        # GC01: <4,4,4> over Q — neither UB nor LB Lean-certified in RtZ.
        gc01 = gcs["GC01"]
        self.assertEqual(gc01["published_bounds"]["strassen_1969_upper_bound_over_z_q"], 49)
        self.assertEqual(gc01["published_bounds"]["alphaevolve_2025_upper_bound_over_c"], 48)
        self.assertFalse(gc01["rtz_lean_certification"]["rtz_lean_certified"])
        self.assertIsNone(gc01["rtz_lean_certification"]["rtz_lean_certified_upper_bound"])
        self.assertIsNone(gc01["rtz_lean_certification"]["rtz_lean_certified_lower_bound"])
        self.assertFalse(gc01["rtz_lean_certification"]["rtz_lean_certified_optimal"])

        # GC02: <3,3,3> over Q — Laderman 23 UB certified via ML001-3; NO LB certified in RtZ.
        gc02 = gcs["GC02"]
        self.assertEqual(gc02["published_bounds"]["laderman_1976_upper_bound_over_z_q"], 23)
        self.assertEqual(gc02["published_bounds"]["blaser_2003_lower_bound_any_field"], 19)
        self.assertEqual(gc02["rtz_lean_certification"]["rtz_lean_certified_upper_bound"], 23)
        self.assertIsNone(gc02["rtz_lean_certification"]["rtz_lean_certified_lower_bound"])
        self.assertFalse(gc02["rtz_lean_certification"]["rtz_lean_certified_optimal"])

        # GC03: Unrestricted O02-2 / O02-3 — 96 / 276 are NOT RtZ-Lean-certified.
        gc03 = gcs["GC03"]
        self.assertFalse(gc03["rtz_lean_certification"]["rtz_lean_certified_unrestricted_96_276"])
        self.assertEqual(gc03["rtz_lean_certification"]["rtz_lean_certified_upper_bound_o02_2"], 102)
        self.assertEqual(gc03["rtz_lean_certification"]["rtz_lean_certified_upper_bound_o02_3"], 292)
        self.assertIsNone(gc03["rtz_lean_certification"]["rtz_lean_certified_lower_bound_o02_2"])
        self.assertIsNone(gc03["rtz_lean_certification"]["rtz_lean_certified_lower_bound_o02_3"])

        # GC04: Cross-country Jacobian accumulation — GraphElimination wired in sbean/replay/Lake (AD01 open).
        gc04 = gcs["GC04"]
        self.assertFalse(gc04["rtz_lean_certification"]["rtz_lean_certified"])
        self.assertTrue(gc04["rtz_lean_certification"]["verifier_wired_in_sbean_and_replay"])
        self.assertTrue(gc04["rtz_lean_certification"]["verifier_in_race_to_zero_lean"])

        # GC05: PolyDAGApprox — v1 optimal does NOT transfer to v2 DAGs.
        gc05 = gcs["GC05"]
        self.assertTrue(gc05["rtz_lean_certification"]["verifier_standalone_lean_exists"])
        self.assertTrue(gc05["rtz_lean_certification"]["verifier_in_race_to_zero_lean"])
        self.assertFalse(gc05["rtz_lean_certification"]["rtz_lean_certified_optimal_v2"])
        self.assertIsNone(gc05["rtz_lean_certification"]["rtz_lean_certified_lower_bound_v2"])

    def test_existing_race_ids_referenced_actually_exist(self) -> None:
        open_races = json.loads(
            (REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8")
        )
        valid_ids = {r["race_id"] for r in open_races["races"]} | set(EXPECTED_WAVE_D_IDS) | {
            "ML039", "ML040", "ML060", "ML068", "ML070", "ML088", "ML092", "ML094", "ML100",
        }
        for c in self.roadmap["candidates"]:
            for rid in c["existing_equivalent_or_related_race_ids"]:
                self.assertIn(rid, valid_ids, msg=f"Unknown race ID {rid} referenced in {c['canonical_id']}")

    def test_wave_d_module_status_matches_repo_state(self) -> None:
        snap = self.roadmap["authoritative_sources_snapshot"]
        wds = snap["wave_d_module_status"]
        for kw in ("poly_dag_approx", "hier_schedule", "comm_comp_schedule"):
            self.assertTrue(wds[kw]["lean_file_exists"])
            self.assertTrue(wds[kw]["sbean_parser_supported"])
            self.assertTrue(wds[kw]["replay_dispatch_present"])
            self.assertTrue(wds[kw]["semantic_check_present"])
            self.assertGreater(wds[kw]["open_races_count"], 0)
        graph_elim_exists = (
            REPO_ROOT / "checkers" / "lean" / "RaceToZero" / "Families" / "GraphElimination.lean"
        ).exists()
        self.assertEqual(snap["graph_elim_status"]["lean_file_exists"], graph_elim_exists)
        self.assertTrue(snap["graph_elim_status"]["sbean_parser_supported"])
        self.assertGreater(snap["graph_elim_status"]["open_races_count"], 0)

    def test_long_term_roadmap_doc_covers_required_sections(self) -> None:
        for race_id in ("ML016", "ML025", "ML055", "ML093", "L04", "T03"):
            self.assertIn(race_id, self.doc_text)
        for family in ("poly_dag_approx", "hier_schedule", "comm_comp_schedule", "graph_elim"):
            self.assertIn(family, self.doc_text)
        for term in (
            "Instance Record",
            "Generalization Result",
            "Parametric Theorem",
            "proven_equivalent",
            "constraint_variant",
            "heuristic_similar",
            "GC01",
            "GC02",
            "GC03",
            "GC04",
            "GC05",
        ):
            self.assertIn(term, self.doc_text)


if __name__ == "__main__":
    unittest.main()
