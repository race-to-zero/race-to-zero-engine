# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for supply_chain/offline_manifest.json and tools/offline_manifest.py."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry.validator import (
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    validate_against_schema,
)
from tools.offline_manifest import (
    BEAN_0_5_3_METADATA_SHA256,
    BEAN_0_5_3_RECORD_SHA256,
    BEAN_0_5_3_SDIST_SHA256,
    BEAN_0_5_3_WHEEL_SHA256,
    DEFAULT_MANIFEST_PATH,
    DEFAULT_SITE_ROOT,
    LEAN_4_14_0_SHA256,
    LEAN_4_36_0_SHA256,
    verify_offline_manifest,
)


class TestOfflineDependencyManifest(unittest.TestCase):
    def test_schema_and_live_digests_pass(self) -> None:
        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "offline-dependency-manifest.schema.json")
        doc = load_json_strict(DEFAULT_MANIFEST_PATH)
        validate_against_schema(doc, schema)

        self.assertEqual(doc["schema_version"], "rtz-offline-dependency-manifest-v1")
        self.assertEqual(
            doc["verification_policy"],
            "fail_closed_on_missing_or_mismatched_digest",
        )
        self.assertEqual(
            doc["offline_reproducibility_claim"],
            "tested_partial_lean_4_14_0_and_stdlib_only_no_indefinite_claim",
        )
        self.assertEqual(doc["mirrors"], [])

        tc_by_name = {tc["name"]: tc for tc in doc["toolchains"]}
        self.assertEqual(tc_by_name["lean"]["archive_or_wheel_sha256"], LEAN_4_14_0_SHA256)
        self.assertIn("local_archive_cached=false", tc_by_name["lean"]["notes"])
        self.assertEqual(
            tc_by_name["lean-companion-bean-strict-v1"]["archive_or_wheel_sha256"],
            LEAN_4_36_0_SHA256,
        )
        self.assertIn(
            "api.github.com/repos/leanprover/lean4/releases/tags/v4.36.0",
            tc_by_name["lean-companion-bean-strict-v1"]["notes"],
        )
        self.assertIn("local_archive_cached=false", tc_by_name["lean-companion-bean-strict-v1"]["notes"])
        self.assertEqual(tc_by_name["bean-lang"]["mirror_status"], "unprovisioned")
        self.assertEqual(tc_by_name["bean-lang"]["archive_or_wheel_sha256"], BEAN_0_5_3_WHEEL_SHA256)
        self.assertIn(BEAN_0_5_3_SDIST_SHA256, tc_by_name["bean-lang"]["notes"])
        self.assertIn(BEAN_0_5_3_RECORD_SHA256, tc_by_name["bean-lang"]["notes"])
        self.assertIn(BEAN_0_5_3_METADATA_SHA256, tc_by_name["bean-lang"]["notes"])
        self.assertIn("local_archive_cached=false", tc_by_name["bean-lang"]["notes"])
        self.assertEqual(tc_by_name["bean-lang"]["dependencies"], [])
        self.assertEqual(tc_by_name["cubeans"]["install_status"], "not_installed_cpu_only")
        self.assertIsNone(tc_by_name["cubeans"]["archive_or_wheel_sha256"])

        notice_by_path = {(n["repo"], n["path"]): n for n in doc["licence_notice_files"]}
        self.assertTrue(notice_by_path[("open-algorithm-agents", "LICENSE")]["present"])
        self.assertFalse(notice_by_path[("open-algorithm-agents", "NOTICE")]["present"])
        self.assertTrue(notice_by_path[("open-algorithm-agents", "THIRD_PARTY_NOTICES.md")]["present"])

        res = verify_offline_manifest(
            doc,
            include_site=DEFAULT_SITE_ROOT.is_dir(),
        )
        self.assertEqual(res["checked_local"], 8)
        self.assertEqual(res["toolchains"], 4)
        self.assertEqual(res["mirrors"], 0)
        if DEFAULT_SITE_ROOT.is_dir():
            self.assertEqual(res["checked_site"], 7)

    def test_tampered_digest_fails_closed(self) -> None:
        doc = json.loads(json.dumps(load_json_strict(DEFAULT_MANIFEST_PATH)))
        doc["local_artifacts"][0]["sha256"] = "0" * 64
        with self.assertRaises(ValidationError) as ctx:
            verify_offline_manifest(doc, include_site=False)
        self.assertIn("Digest mismatch", str(ctx.exception))

    def test_missing_required_artifact_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            doc = json.loads(json.dumps(load_json_strict(DEFAULT_MANIFEST_PATH)))
            with self.assertRaises(ValidationError) as ctx:
                verify_offline_manifest(doc, repo_root=Path(td), include_site=False)
            self.assertIn("Missing required local artifact", str(ctx.exception))

    def test_cli_check_passes_and_fails_on_tampered_manifest(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "tools.offline_manifest", "--check", "--include-site"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("OFFLINE MANIFEST CHECK PASS", proc.stdout)

        with tempfile.TemporaryDirectory() as td:
            bad = json.loads(json.dumps(load_json_strict(DEFAULT_MANIFEST_PATH)))
            bad["local_artifacts"][0]["bytes"] += 1
            bad_path = Path(td) / "bad_manifest.json"
            bad_path.write_text(json.dumps(bad), encoding="utf-8")
            bad_proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "tools.offline_manifest",
                    "--check",
                    "--manifest",
                    str(bad_path),
                    "--no-include-site",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(bad_proc.returncode, 0)
            self.assertIn("FAIL", bad_proc.stderr)


if __name__ == "__main__":
    unittest.main()
