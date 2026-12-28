# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for licence_provenance.json (rtz-licence-provenance-v1) and fail-closed production guards."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.provenance import (
    DEFAULT_PROVENANCE_PATH,
    assert_no_uncleared_sources_in_production,
    load_provenance,
    validate_provenance,
)
from challenges.registry.validator import (
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    load_registry,
    validate_against_schema,
)


class TestLicenceProvenance(unittest.TestCase):
    def test_schema_and_live_validation_pass(self) -> None:
        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "licence-provenance.schema.json")
        doc = load_provenance(DEFAULT_PROVENANCE_PATH)
        validate_against_schema(doc, schema)
        summary = validate_provenance(doc)

        self.assertEqual(summary["registry_references"], 21)
        self.assertEqual(summary["registry_families"], 144)
        self.assertEqual(
            summary["families_citing_gm"],
            ["L05", "L06", "M01", "M02", "M03", "M04", "M05", "M06"],
        )
        self.assertEqual(summary["expansion_external_refs"], 5)
        self.assertEqual(summary["tutorials"], 3)
        self.assertEqual(summary["code_imported_count"], 0)
        self.assertEqual(summary["test_data_imported_count"], 0)
        self.assertEqual(summary["qualified_human_legal_reviews_completed"], 0)

    def test_gm_reciprocity_audit_is_strictly_excluded(self) -> None:
        doc = load_provenance()
        gm = doc["registry_references"]["gm"]
        self.assertEqual(gm["url"], "https://github.com/gpu-mode/reference-kernels")
        self.assertIn("June 9 Researcher Reciprocity License", gm["licence"])
        self.assertEqual(
            gm["redistribution_permission"],
            "restricted_do_not_redistribute_without_legal_review",
        )
        self.assertEqual(gm["production_clearance"], "excluded_pending_legal_review")
        self.assertIs(gm["code_imported"], False)
        self.assertIs(gm["test_data_imported"], False)
        self.assertIs(gm["rewrite_does_not_clear_licence"], True)
        self.assertIs(gm["requires_qualified_human_legal_review"], True)

    def test_activating_gm_family_fails_closed(self) -> None:
        doc = load_provenance()
        reg = json.loads(json.dumps(load_registry()))
        m01 = next(f for f in reg["families"] if f["id"] == "M01")
        m01["publication"] = "open"
        m01["record_enabled"] = True
        with self.assertRaises(ValidationError) as ctx:
            assert_no_uncleared_sources_in_production(doc, registry=reg)
        self.assertIn("gm", str(ctx.exception))
        self.assertIn("M01", str(ctx.exception))

    def test_clearing_gm_without_review_rejected_by_validator(self) -> None:
        mutated = json.loads(json.dumps(load_provenance()))
        mutated["registry_references"]["gm"]["production_clearance"] = "cleared"
        with self.assertRaises(ValidationError):
            validate_provenance(mutated)

    def test_cli_validator_exits_zero_without_runtime_warning(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.provenance.validator"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertEqual(proc.stderr.strip(), "")
        self.assertIn("LICENCE PROVENANCE VALIDATION: PASS", proc.stdout)
        self.assertIn("gm_citing=8", proc.stdout)


if __name__ == "__main__":
    unittest.main()
