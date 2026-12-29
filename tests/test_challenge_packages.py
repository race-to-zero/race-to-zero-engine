# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for standardized challenge packages, 144-family coverage matrix, and offline export."""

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

from challenges.coverage.generate_coverage import OUTPUT_PATH as MATRIX_PATH, build_coverage_matrix
from challenges.packages import (
    DEFAULT_CHALLENGES_ROOT,
    MATURITY_LEVELS,
    compute_live_maturity,
    export_offline_research_package,
    generate_agent_brief,
    init_challenge_scaffold,
    list_challenge_packages,
    load_challenge_package,
    validate_challenge_package,
)
from challenges.registry import DEFAULT_SCHEMAS_DIR, load_json_strict, validate_against_schema


class TestCoverageMatrix(unittest.TestCase):
    def test_generate_coverage_check_matches_byte_for_byte(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.coverage.generate_coverage", "--check"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("COVERAGE CHECK PASS: 144 families, 433 cases", proc.stdout)

    def test_matrix_schema_counts_and_honesty(self) -> None:
        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "challenge-coverage.schema.json")
        doc = load_json_strict(MATRIX_PATH, max_bytes=2_097_152, max_depth=16)
        validate_against_schema(doc, schema)

        self.assertEqual(doc["schema_version"], "rtz-challenge-coverage-v1")
        self.assertEqual(doc["family_count"], 144)
        self.assertEqual(doc["total_case_count"], 433)
        self.assertEqual(len(doc["families"]), 144)
        self.assertEqual(sum(e["case_count"] for e in doc["families"]), 433)
        self.assertEqual(
            doc["maturity_rubric"],
            {str(k): v for k, v in MATURITY_LEVELS.items()},
        )

        by_id = {e["race_id"]: e for e in doc["families"]}
        self.assertEqual(len(by_id), 144)
        open_doc = load_json_strict(DEFAULT_CHALLENGES_ROOT / "open_races.json", max_bytes=8_388_608, max_depth=16)
        open_primary = {
            r["race_id"] for r in open_doc["races"] if r.get("source", "primary") == "primary"
        }
        self.assertEqual(len(open_primary), 135)
        for e in doc["families"]:
            expected_act = "open" if e["race_id"] in open_primary else "draft"
            self.assertEqual(e["activation_status"], expected_act, e["race_id"])
            self.assertEqual(e["maturity_label"], MATURITY_LEVELS[e["maturity_level"]])
            self.assertGreaterEqual(e["maturity_level"], 0)
            self.assertLessEqual(e["maturity_level"], 5)

        # Zero fake promotion: non-open families without .sbean refs/baselines stay < Level 2
        for e in doc["families"]:
            if e["race_id"] in open_primary:
                self.assertIn(e["maturity_level"], {3, 4})
            elif not (e["reference_sbean_exists"] and e["baseline_exists"]):
                self.assertLess(e["maturity_level"], 2, e["race_id"])

        # Domain totals match registry (100 ML, 44 general)
        self.assertEqual(doc["summary"]["by_domain"]["ml"]["total_families"], 100)
        self.assertEqual(doc["summary"]["by_domain"]["general"]["total_families"], 44)

        # Honest pilot notes
        self.assertFalse(by_id["A01"]["backward_supported"])
        self.assertIn("tile_plan_only", by_id["A01"]["notes"])
        self.assertFalse(by_id["M01"]["cost_independently_verifiable"])
        self.assertFalse(by_id["E08"]["cost_independently_verifiable"])


class TestChallengePackages(unittest.TestCase):
    PILOT_IDS = ("M03", "N03", "A01", "M01", "M02")

    def test_all_five_pilot_packages_listed_and_valid(self) -> None:
        listed = {item["race_id"]: item for item in list_challenge_packages()}
        for rid in self.PILOT_IDS:
            self.assertIn(rid, listed)
            pkg_dir = DEFAULT_CHALLENGES_ROOT / rid / "v1"
            report = validate_challenge_package(pkg_dir)
            self.assertTrue(report["valid"], rid)
            self.assertEqual(report["race_id"], rid)
            expected_status = "open" if rid == "A01" else "draft"
            self.assertEqual(report["activation_status"], expected_status, rid)
            loaded = load_challenge_package(rid, "v1")
            self.assertEqual(loaded["metadata"]["race_id"], rid)
            self.assertGreater(len(loaded["cases"]["cases"]), 0)

        # M03 manifest exists and declares positive + negative tests cleanly
        m03_manifest = load_json_strict(DEFAULT_CHALLENGES_ROOT / "M03" / "v1" / "tests" / "manifest.json")
        self.assertEqual(m03_manifest["race_id"], "M03")
        kinds = {t["kind"] for t in m03_manifest["tests"]}
        self.assertEqual(kinds, {"positive", "negative"})

    def test_live_maturity_transitions_strictly_from_real_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "X01" / "v1"
            p.mkdir(parents=True)
            self.assertEqual(compute_live_maturity(p, has_spec=False), (0, "PROPOSED"))
            self.assertEqual(compute_live_maturity(p, has_spec=True), (1, "SPECIFIED"))
            # File presence alone MUST stay Level 1 until execution/proof checks are recorded.
            (p / "reference.sbean").write_text("ref", encoding="utf-8")
            (p / "baseline.sbean").write_text("base", encoding="utf-8")
            (p / "contract.lean").write_text("theorem t : True := trivial", encoding="utf-8")
            (p / "checker.lean").write_text("def c := true", encoding="utf-8")
            self.assertEqual(compute_live_maturity(p, has_spec=True), (1, "SPECIFIED"))
            self.assertEqual(
                compute_live_maturity(
                    p,
                    has_spec=True,
                    recorded_checks={"reference_executed_ok": True, "baseline_executed_ok": True},
                ),
                (2, "EXECUTABLE"),
            )
            self.assertEqual(
                compute_live_maturity(
                    p,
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
            # Level 4 must NOT require circular activation_status="open".
            self.assertEqual(
                compute_live_maturity(
                    p,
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
            self.assertEqual(
                compute_live_maturity(
                    p,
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

    def test_init_challenge_scaffold_creates_no_fake_sbean_or_lean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg_dir = init_challenge_scaffold("O02", Path(tmp))
            self.assertEqual(list(pkg_dir.rglob("*.sbean")), [])
            self.assertEqual(list(pkg_dir.rglob("*.lean")), [])
            report = validate_challenge_package(pkg_dir)
            self.assertTrue(report["valid"])
            self.assertEqual(report["race_id"], "O02")
            self.assertEqual(report["activation_status"], "draft")
            self.assertEqual(report["live_maturity_level"], 1)

    def test_generate_agent_brief_trusted_and_backward_accurate(self) -> None:
        for train_id in ("F01", "A01", "M02"):
            brief = generate_agent_brief(train_id)
            self.assertIn("requires_backward: true", brief)
            self.assertIn("bwd_dag", brief)
            self.assertIn("TRUSTED TEMPLATE — NO EXTERNAL PROSE", brief)
            self.assertIn("Participation is unpaid", brief)

        m01_brief = generate_agent_brief("M01")
        self.assertIn("requires_backward: false", m01_brief)
        self.assertIn("TIMING ONLY", m01_brief)

        with self.assertRaises(KeyError):
            generate_agent_brief("UNKNOWN")

    def test_export_offline_research_package_manifest_sha256(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            result = export_offline_research_package("M03", Path(tmp))
            export_dir = Path(result["export_dir"])
            manifest_path = Path(result["manifest_path"])
            self.assertTrue(manifest_path.is_file())
            self.assertTrue((export_dir / "metadata" / "contract.json").is_file())
            self.assertTrue((export_dir / "metadata" / "dependency_pins.json").is_file())
            self.assertTrue((export_dir / "metadata" / "agent.txt").is_file())

            # Verify every single line in manifest.sha256 matches actual bytes
            lines = [ln for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(lines), result["file_count"])
            for line in lines:
                expected_hex, rel = line.split("  ", 1)
                target = export_dir / rel
                self.assertTrue(target.is_file(), rel)
                actual_hex = hashlib.sha256(target.read_bytes()).hexdigest()
                self.assertEqual(actual_hex, expected_hex, rel)
                self.assertNotIn("private", rel.lower())
                self.assertNotIn("secret", rel.lower())


if __name__ == "__main__":
    unittest.main()
