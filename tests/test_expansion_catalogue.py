# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the unified 120-proposal expansion map, coverage audit, evidence-backed maturity, and split snapshot."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.classical.validator import load_aliases, validate_aliases
from challenges.contracts import get_race_contract, training_races_requiring_backward
from challenges.coverage.generate_coverage import build_coverage_matrix
from challenges.expansion.validator import (
    DEFAULT_COVERAGE_AUDIT_PATH,
    DEFAULT_PROPOSAL_MAP_PATH,
    EXPECTED_DEDUP_MAP,
    EXPECTED_DUPLICATE_COUNT,
    EXPECTED_TOTAL_PROPOSAL_IDS,
    EXPECTED_UNIQUE_CANONICAL_COUNT,
    load_coverage_audit,
    load_proposal_map,
    validate_coverage_audit,
    validate_proposal_map,
)
from challenges.packages import compute_live_maturity
from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    load_registry,
    validate_against_schema,
)
from tools.export_snapshot import _compute_counts

HANDOFF_PROBLEMS_PATH = Path("/data/RaceToZero/Race-to-Zero-Problems.json")
MAX_PUBLIC_SNAPSHOT_BYTES = 8 * 1024 * 1024
MAX_EXPANSION_CATALOGUE_BYTES = 300 * 1024
MAX_DEV_SNAPSHOT_BYTES = 1_048_576


class TestExpansionProposalMapAndAudit(unittest.TestCase):
    @unittest.skipUnless(
        HANDOFF_PROBLEMS_PATH.is_file(),
        "External handoff file not present in clean checkout",
    )
    def test_problems_json_remains_byte_identical_to_handoff(self) -> None:
        self.assertEqual(
            DEFAULT_PROBLEMS_PATH.read_bytes(),
            HANDOFF_PROBLEMS_PATH.read_bytes(),
        )

    def test_generate_expansion_check_is_byte_reproducible(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.expansion.generate_expansion", "--check"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("EXPANSION GEN CHECK PASS: total=120 unique=113 dups=7", proc.stdout)

    def test_validator_cli_passes(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.expansion.validator"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("EXPANSION VALIDATION: PASS", proc.stdout)

    def test_exact_120_proposals_dedup_and_draft_locks(self) -> None:
        pm = load_proposal_map(DEFAULT_PROPOSAL_MAP_PATH)
        summary = validate_proposal_map(pm)
        self.assertEqual(summary["total_proposal_ids"], EXPECTED_TOTAL_PROPOSAL_IDS)
        self.assertEqual(summary["unique_canonical_count"], EXPECTED_UNIQUE_CANONICAL_COUNT)
        self.assertEqual(summary["duplicate_count"], EXPECTED_DUPLICATE_COUNT)
        self.assertEqual(summary["pilot_count"], 7)

        proposals = pm["proposals"]
        by_id = {p["proposal_id"]: p for p in proposals}
        expected_ids = {f"CL{i:02d}" for i in range(1, 43)} | {
            f"ML{i:02d}" for i in range(1, 79)
        }
        self.assertEqual(set(by_id.keys()), expected_ids)

        dups = {
            p["proposal_id"]: p["duplicate_of"]
            for p in proposals
            if p["duplicate_of"] is not None
        }
        self.assertEqual(dups, EXPECTED_DEDUP_MAP)

        for dup_id, canon_id in EXPECTED_DEDUP_MAP.items():
            self.assertIn(canon_id, by_id[dup_id]["aliases"])
            self.assertIn(dup_id, by_id[canon_id]["aliases"])

        for p in proposals:
            self.assertEqual(p["publication"], "draft")
            self.assertIs(p["record_enabled"], False)
            self.assertIs(p["dispatch_enabled"], False)

        # Distinctness guarantees
        self.assertIn("K06", by_id["ML01"]["related_existing_ids"])
        self.assertIn("K06", by_id["ML02"]["related_existing_ids"])
        self.assertIn("K06", by_id["ML03"]["related_existing_ids"])
        self.assertIn("K06", by_id["ML04"]["related_existing_ids"])
        self.assertIn("K06", by_id["ML05"]["related_existing_ids"])
        self.assertEqual(by_id["CL01"]["disposition"], "extension_or_case")
        self.assertIn("G02", by_id["CL01"]["related_existing_ids"])
        self.assertIsNone(by_id["CL03"]["duplicate_of"])
        self.assertIn("negative-cycle", by_id["CL03"]["rationale"].lower())
        self.assertNotEqual(by_id["CL01"]["canonical_key"], by_id["CL03"]["canonical_key"])

        # E-Means stays in research queue (Lu, Tong & Traore, NOT EM)
        self.assertEqual(by_id["CL10"]["priority"], "research")
        self.assertEqual(by_id["CL10"]["disposition"], "research_or_dependency_gap")
        self.assertEqual(by_id["ML18"]["duplicate_of"], "CL10")
        self.assertIn("Lu", by_id["CL10"]["rationale"])
        ml18_pair = next(p for p in pm["deduplication_pairs"] if p["duplicate_id"] == "ML18")
        self.assertIn("NOT EM", ml18_pair["reason"])

        # Pilot modules exist on disk and match exact expected paths
        expected_pilots = {
            "CL01": "challenges/classical/pilots/cl01_route_finding.py",
            "CL07": "challenges/classical/pilots/cl07_kmeans.py",
            "CL13": "challenges/classical/pilots/cl13_stable_sort.py",
            "CL19": "challenges/classical/pilots/cl19_edit_distance.py",
            "ML01": "challenges/expansion/pilots/ml01_linear_svm.py",
            "ML02": "challenges/expansion/pilots/ml02_kernel_svm_smo.py",
            "ML28": "challenges/expansion/pilots/ml28_decoder_block.py",
            "ML39": "challenges/expansion/pilots/ml39_moe_training.py",
        }
        for pid, rel_path in expected_pilots.items():
            self.assertEqual(by_id[pid]["pilot_module"], rel_path, pid)
            self.assertTrue((REPO_ROOT / rel_path).is_file(), f"Missing pilot {rel_path}")
        self.assertEqual(by_id["ML02"]["priority"], "first")
        self.assertEqual(
            set(pm["pilot_canonical_ids"]),
            {"CL01", "CL07", "CL13", "CL19", "ML01", "ML28", "ML39"},
        )

    def test_coverage_audit_and_d05_k07_reconciliation(self) -> None:
        ca = load_coverage_audit(DEFAULT_COVERAGE_AUDIT_PATH)
        summary = validate_coverage_audit(ca)
        self.assertEqual(summary["model_family_count"], 10)
        self.assertEqual(summary["external_reference_count"], 5)
        self.assertEqual(summary["orientation_total"], 360)
        self.assertEqual(ca["orientation_gaps"]["label"], "orientation_only_no_quotas")

        bwd_ids = training_races_requiring_backward()
        self.assertIn("D05", bwd_ids)
        self.assertNotIn("K07", bwd_ids)
        self.assertEqual(ca["baseline"]["backward_contracts"], len(bwd_ids))
        self.assertTrue(get_race_contract("D05")["requires_backward"])
        self.assertFalse(get_race_contract("K07")["requires_backward"])

        # Orientation-only gap totals match expected 180+40+60+40+20+20=360
        by_area = {row["area"]: row["orientation_count"] for row in ca["orientation_gaps"]["areas"]}
        self.assertEqual(sum(by_area.values()), 360)

    def test_expanded_aliases_cover_required_families_and_methods(self) -> None:
        aliases_doc = load_aliases()
        validate_aliases(aliases_doc)
        by_id = aliases_doc["aliases"]
        for required_id in (
            "A01", "M01", "M02", "M03", "N03", "D05",
            "G01", "G02", "G08", "H04", "N05",
            "K01", "K02", "K03", "K04", "K05", "K06", "K07", "K08",
        ):
            self.assertIn(required_id, by_id, f"Missing alias entry for {required_id}")
        blob = json.dumps(aliases_doc, ensure_ascii=False).lower()
        for token in ("a*", "dijkstra", "lloyd", "elkan", "smo"):
            self.assertIn(token, blob, f"Missing alias token {token!r}")

    def test_temp_fixtures_new_id_changed_case_count_and_overlap(self) -> None:
        pm = json.loads(json.dumps(load_proposal_map(DEFAULT_PROPOSAL_MAP_PATH)))
        # 1. Add a new synthetic proposal ID
        new_entry = json.loads(json.dumps(pm["proposals"][-1]))
        new_entry["proposal_id"] = "ML79"
        new_entry["canonical_key"] = "ml79-synthetic-fixture"
        new_entry["title"] = "Synthetic fixture extension"
        new_entry["duplicate_of"] = None
        new_entry["aliases"] = ["ML79"]
        new_entry["pilot_module"] = None
        pm["proposals"].append(new_entry)
        pm["total_proposal_ids"] += 1
        pm["unique_canonical_count"] += 1
        pm["counts"]["by_source_list"][new_entry["source_list"]] += 1
        pm["counts"]["by_domain"][new_entry["domain"]] += 1
        pm["counts"]["by_area"][new_entry["area"]] += 1
        pm["counts"]["by_priority"][new_entry["priority"]] += 1
        pm["counts"]["by_disposition"][new_entry["disposition"]] += 1
        pm["counts"]["by_evaluation_track"][new_entry["evaluation_track"]] += 1
        pm["counts"]["by_maturity_level"][str(new_entry["maturity_level"])] += 1
        res_new = validate_proposal_map(pm)
        self.assertEqual(res_new["total_proposal_ids"], 121)
        self.assertEqual(res_new["unique_canonical_count"], 114)

        # 2. Add an overlapping duplicate proposal pointing to ML79
        dup_entry = json.loads(json.dumps(new_entry))
        dup_entry["proposal_id"] = "ML80"
        dup_entry["canonical_key"] = "ml80-overlap-fixture"
        dup_entry["duplicate_of"] = "ML79"
        dup_entry["aliases"] = ["ML80", "ML79"]
        pm["proposals"].append(dup_entry)
        pm["total_proposal_ids"] += 1
        pm["duplicate_count"] += 1
        res_dup = validate_proposal_map(pm)
        self.assertEqual(res_dup["total_proposal_ids"], 122)
        self.assertEqual(res_dup["unique_canonical_count"], 114)
        self.assertEqual(res_dup["duplicate_count"], 8)

        # Duplicate chains must be rejected
        chain_bad = json.loads(json.dumps(pm))
        chain_bad["proposals"][-1]["duplicate_of"] = "ML15"
        with self.assertRaises(ValidationError):
            validate_proposal_map(chain_bad)

        # Non-draft proposal must be rejected
        open_bad = json.loads(json.dumps(pm))
        open_bad["proposals"][0]["record_enabled"] = True
        with self.assertRaises(ValidationError):
            validate_proposal_map(open_bad)

        # 3. Changing a case count in a fixture registry updates counts dynamically
        reg = load_registry()
        mutated_reg = json.loads(json.dumps(reg))
        extra_case = dict(mutated_reg["families"][0]["cases"][0])
        extra_case["case_id"] = f"{mutated_reg['families'][0]['id']}-fixture-extra"
        mutated_reg["families"][0]["cases"].append(extra_case)
        counts = _compute_counts(mutated_reg["families"], mutated_reg["tutorials"], [])
        self.assertEqual(counts["total_cases"], 434)
        self.assertEqual(counts["draft_families"], 144)


class TestEvidenceBackedMaturity(unittest.TestCase):
    def test_file_presence_alone_stays_level_1_and_level_4_needs_no_open_status(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp)
            (pkg / "challenge.toml").write_text("race_id = 'M03'\n", encoding="utf-8")
            (pkg / "reference.sbean").write_text("#@sbean version=1\n", encoding="utf-8")
            (pkg / "baseline.sbean").write_text("#@sbean version=1\n", encoding="utf-8")
            (pkg / "contract.lean").write_text("-- stub\n", encoding="utf-8")
            (pkg / "checker.lean").write_text("-- stub\n", encoding="utf-8")

            # Without recorded execution/proof checks, file presence stays Level 1!
            self.assertEqual(
                compute_live_maturity(pkg, has_spec=True),
                (1, "SPECIFIED"),
            )
            self.assertEqual(
                compute_live_maturity(pkg, has_spec=True, recorded_checks={}),
                (1, "SPECIFIED"),
            )

            # Level 2 requires recorded execution of BOTH reference and baseline
            self.assertEqual(
                compute_live_maturity(
                    pkg,
                    has_spec=True,
                    recorded_checks={"reference_executed_ok": True, "baseline_executed_ok": False},
                ),
                (1, "SPECIFIED"),
            )
            self.assertEqual(
                compute_live_maturity(
                    pkg,
                    has_spec=True,
                    recorded_checks={"reference_executed_ok": True, "baseline_executed_ok": True},
                ),
                (2, "EXECUTABLE"),
            )

            # Level 3 requires proof replay + clean axioms
            self.assertEqual(
                compute_live_maturity(
                    pkg,
                    has_spec=True,
                    recorded_checks={
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                    },
                ),
                (3, "FORMALISED"),
            )

            # Level 4 works with activation_status="draft" (NO circular open requirement!)
            self.assertEqual(
                compute_live_maturity(
                    pkg,
                    has_spec=True,
                    activation_status="draft",
                    recorded_checks={
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                        "independent_readiness_reviewed": True,
                    },
                ),
                (4, "COMPETITION_READY"),
            )

            # Level 5 requires recorded reproduction receipts
            self.assertEqual(
                compute_live_maturity(
                    pkg,
                    has_spec=True,
                    activation_status="draft",
                    recorded_checks={
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                        "independent_readiness_reviewed": True,
                        "reproduction_receipts_verified": True,
                    },
                ),
                (5, "INDEPENDENTLY_REPRODUCED"),
            )

    def test_m03_evidence_record_keeps_level_3_honestly(self) -> None:
        ev_path = REPO_ROOT / "challenges" / "M03" / "v1" / "evidence_record.json"
        self.assertTrue(ev_path.is_file())
        ev = load_json_strict(ev_path)
        self.assertTrue(ev["recorded_checks"]["reference_executed_ok"])
        self.assertTrue(ev["recorded_checks"]["baseline_executed_ok"])
        self.assertTrue(ev["recorded_checks"]["proof_replayed_ok"])
        self.assertTrue(ev["recorded_checks"]["axioms_clean"])
        self.assertFalse(ev["recorded_checks"]["independent_readiness_reviewed"])
        self.assertFalse(ev["recorded_checks"]["reproduction_receipts_verified"])

        matrix = build_coverage_matrix()
        self.assertEqual(
            matrix["summary"]["by_maturity_level"],
            {"0": 5, "1": 3, "2": 0, "3": 123, "4": 13, "5": 0},
        )
        m03_row = next(r for r in matrix["families"] if r["race_id"] == "M03")
        self.assertEqual(m03_row["maturity_level"], 3)
        self.assertEqual(m03_row["maturity_label"], "FORMALISED")


class TestSplitSnapshotExport(unittest.TestCase):
    def test_public_and_dev_split_snapshots_size_hash_and_schema(self) -> None:
        public_snap_path = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
        cat_path = REPO_ROOT / "snapshots" / "public" / "expansion-catalogue.json"
        manifest_path = REPO_ROOT / "snapshots" / "public" / "manifest.sha256"
        dev_snap_path = REPO_ROOT / "snapshots" / "dev-fixtures" / "snapshot.json"

        pub_bytes = public_snap_path.read_bytes()
        cat_bytes = cat_path.read_bytes()
        dev_bytes = dev_snap_path.read_bytes()

        self.assertLess(len(pub_bytes), MAX_PUBLIC_SNAPSHOT_BYTES)
        self.assertLess(len(cat_bytes), MAX_EXPANSION_CATALOGUE_BYTES)
        self.assertLess(len(dev_bytes), MAX_DEV_SNAPSHOT_BYTES)

        pub_sha = hashlib.sha256(pub_bytes).hexdigest()
        cat_sha = hashlib.sha256(cat_bytes).hexdigest()
        manifest_entries = {}
        for line in manifest_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                digest, rel = line.split("  ", 1)
                manifest_entries[rel] = digest
        self.assertEqual(manifest_entries.get("snapshot.json"), pub_sha)
        self.assertEqual(manifest_entries.get("expansion-catalogue.json"), cat_sha)

        snap_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        pub_doc = load_json_strict(public_snap_path, max_bytes=MAX_PUBLIC_SNAPSHOT_BYTES)
        dev_doc = load_json_strict(dev_snap_path)
        validate_against_schema(pub_doc, snap_schema)
        validate_against_schema(dev_doc, snap_schema)

        exp_sum = pub_doc["expansion_summary"]
        self.assertEqual(exp_sum["catalogue_file"], "expansion-catalogue.json")
        self.assertEqual(exp_sum["catalogue_sha256"], cat_sha)
        self.assertEqual(exp_sum["total_proposal_ids"], 120)
        self.assertEqual(exp_sum["unique_canonical_count"], 113)
        self.assertEqual(exp_sum["duplicate_count"], 7)
        self.assertEqual(exp_sum["backward_contracts"], len(training_races_requiring_backward()))
        self.assertEqual(len(exp_sum["pilots"]), 8)

        cat_doc = load_json_strict(cat_path)
        self.assertEqual(cat_doc["schema_version"], "rtz-expansion-catalogue-v1")
        validate_proposal_map(cat_doc["proposal_map"])
        validate_coverage_audit(cat_doc["coverage_audit"])


if __name__ == "__main__":
    unittest.main()
