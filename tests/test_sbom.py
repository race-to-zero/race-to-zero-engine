# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/sbom.py and agent-instruction-manifest.schema.json."""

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

from challenges.registry import (
    DEFAULT_SCHEMAS_DIR,
    ValidationError,
    load_json_strict,
    validate_against_schema,
)
from security.site_origin import CANONICAL_SITE_ORIGIN
from tools.sbom import (
    DEFAULT_SITE_ROOT,
    build_cyclonedx_sbom,
    build_inventory,
    scan_workflow_action_pins,
)


class TestAgentInstructionManifestSchema(unittest.TestCase):
    def setUp(self) -> None:
        self.schema = load_json_strict(
            DEFAULT_SCHEMAS_DIR / "agent-instruction-manifest.schema.json"
        )
        self.valid_manifest = {
            "schema_version": "rtz-agent-instruction-manifest-v1",
            "manifest_id": "rtz-home-n03-v1",
            "version": 1,
            "origin": CANONICAL_SITE_ORIGIN,
            "issued_utc": "2026-12-28T15:00:00Z",
            "expires_utc": "2027-01-28T15:00:00Z",
            "permitted_capabilities": [
                "read_only",
                "text_only",
                "local_validation_only",
            ],
            "forbidden_capabilities": [
                "software_install",
                "credential_access",
                "arbitrary_fs",
                "unrestricted_shell",
                "hardware_exec",
                "financial_spend",
                "permission_change",
                "autonomous_spawn",
            ],
            "requires_human_confirmation_for": [
                "public_github_issue_submission",
                "opt_in_client_search",
            ],
            "expected_cost_notice": "Participation is unpaid. You cover your own AI use and any computing costs you choose.",
            "instructions_sha256": "a" * 64,
            "signature_scheme": "ed25519",
            "key_id": "rtz-root-2026-01",
            "signature": "ZmFrZS1zaWctZm9yLXNjaGVtYS10ZXN0",
        }

    def test_valid_manifest_passes(self) -> None:
        validate_against_schema(self.valid_manifest, self.schema)
        hybrid_str = dict(
            self.valid_manifest,
            signature_scheme="hybrid-ed25519-ml-dsa-65",
            signature="A" * 5000,
        )
        validate_against_schema(hybrid_str, self.schema)
        unsigned = dict(
            self.valid_manifest,
            signature_scheme="unsigned_local_dev",
            key_id=None,
            signature=None,
        )
        validate_against_schema(unsigned, self.schema)
        structured_single = dict(
            self.valid_manifest,
            signature={
                "algorithm": "ed25519",
                "key_id": "rtz-root-2026-01",
                "payload_sha256": "b" * 64,
                "sig_b64": "ZmFrZS1zaWc=",
            },
        )
        validate_against_schema(structured_single, self.schema)
        structured_hybrid = dict(
            self.valid_manifest,
            signature_scheme="hybrid-ed25519-ml-dsa-65",
            signature={
                "algorithm": "hybrid-ed25519-ml-dsa-65",
                "payload_sha256": "b" * 64,
                "signatures": [
                    {"algorithm": "ed25519", "key_id": "ed-1", "sig_b64": "ZWRzaWc="},
                    {"algorithm": "ml-dsa-65", "key_id": "pq-1", "sig_b64": "A" * 4412},
                ],
            },
        )
        validate_against_schema(structured_hybrid, self.schema)

        bad_structured = dict(
            self.valid_manifest,
            signature={
                "algorithm": "ed25519",
                "payload_sha256": "b" * 64,
                "public_key_pem": "inline-forbidden",
            },
        )
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_structured, self.schema)

    def test_inline_keys_and_keyrings_rejected(self) -> None:
        for forbidden_key in (
            "public_key",
            "public_key_pem",
            "public_key_pem_or_b64",
            "signing_key",
            "private_key",
            "private_key_pem",
            "keyring",
            "trust_keyring",
            "inline_key",
        ):
            with self.subTest(forbidden_key=forbidden_key):
                bad = dict(self.valid_manifest)
                bad[forbidden_key] = "inline-key-material"
                with self.assertRaises(ValidationError):
                    validate_against_schema(bad, self.schema)

    def test_bad_capabilities_origin_and_digest_rejected(self) -> None:
        bad_perm = dict(self.valid_manifest, permitted_capabilities=["unrestricted_shell"])
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_perm, self.schema)

        bad_forb = dict(
            self.valid_manifest,
            forbidden_capabilities=self.valid_manifest["forbidden_capabilities"][:-1],
        )
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_forb, self.schema)

        bad_origin = dict(self.valid_manifest, origin="http://insecure.example/")
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_origin, self.schema)

        bad_sha = dict(self.valid_manifest, instructions_sha256="not-a-sha256")
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_sha, self.schema)


class TestSbomAndWorkflowPins(unittest.TestCase):
    def test_cli_check_passes_on_real_repos(self) -> None:
        cmd = [sys.executable, "-m", "tools.sbom", "--check"]
        if not DEFAULT_SITE_ROOT.is_dir():
            cmd.append("--no-include-site")
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("SBOM CHECK PASS", proc.stdout)
        self.assertIn("0 unpinned", proc.stdout)
        self.assertIn("not_installed_or_disabled_cpu_pilot", proc.stdout)

    def test_unpinned_floating_tags_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            wf_dir = Path(tmp) / "workflows"
            wf_dir.mkdir()
            (wf_dir / "bad.yml").write_text(
                "\n".join(
                    [
                        "jobs:",
                        "  test:",
                        "    steps:",
                        "      - uses: actions/checkout@v4",
                        "      - uses: actions/setup-python@main",
                        "      - uses: actions/cache@1234567",
                        "      - uses: docker://alpine:latest",
                        "      - uses: ./.github/actions/local-helper",
                        "      # - uses: actions/ignored-comment@v1",
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            res = scan_workflow_action_pins(wf_dir, repo_label="synthetic")
            self.assertEqual(len(res["violations"]), 4)
            bad_actions = {v["action"] for v in res["violations"]}
            self.assertEqual(
                bad_actions,
                {
                    "actions/checkout",
                    "actions/setup-python",
                    "actions/cache",
                    "docker://alpine:latest",
                },
            )

    def test_cli_check_exits_nonzero_on_unpinned_workflow(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fake_repo = Path(tmp) / "repo"
            (fake_repo / ".github" / "workflows").mkdir(parents=True)
            (fake_repo / ".github" / "workflows" / "ci.yml").write_text(
                "steps:\n  - uses: actions/checkout@v4\n",
                encoding="utf-8",
            )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "tools.sbom",
                    "--check",
                    "--no-include-site",
                    "--repo-root",
                    str(fake_repo),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("SBOM CHECK FAIL", proc.stderr)
            self.assertIn("actions/checkout@v4", proc.stderr)

    def test_cyclonedx_determinism_and_shape(self) -> None:
        inv = build_inventory(REPO_ROOT, include_site=DEFAULT_SITE_ROOT.is_dir())
        bom_1 = build_cyclonedx_sbom(inv)
        bom_2 = build_cyclonedx_sbom(inv)
        raw_1 = json.dumps(bom_1, indent=2, sort_keys=True)
        raw_2 = json.dumps(bom_2, indent=2, sort_keys=True)
        self.assertEqual(raw_1, raw_2)
        self.assertEqual(bom_1["bomFormat"], "CycloneDX")
        self.assertEqual(bom_1["specVersion"], "1.5")
        self.assertNotIn("serialNumber", bom_1)
        self.assertNotIn("timestamp", bom_1.get("metadata", {}))
        names = [c["name"] for c in bom_1["components"]]
        self.assertIn("bean-lang", names)
        self.assertIn("cubeans", names)
        self.assertIn("lean4-checker-toolchain", names)
        self.assertIn("gpu-toolchain", names)
        # Ensure components sorted deterministically by (type, name, version)
        keys = [(c["type"], c["name"], c["version"]) for c in bom_1["components"]]
        self.assertEqual(keys, sorted(keys))


class TestReleaseDecisionSchema(unittest.TestCase):
    def setUp(self) -> None:
        self.schema = load_json_strict(
            DEFAULT_SCHEMAS_DIR / "release-decision.schema.json"
        )
        self.valid_decision = {
            "schema_version": "rtz-release-decision-v1",
            "detached": True,
            "stage": "stage_0_static_website",
            "eng_repo_commit_sha": "a" * 40,
            "site_repo_commit_sha": "b" * 40,
            "candidate_run_id": 12345,
            "snapshot_sha256": "c" * 64,
            "artifact_tar_sha256": "d" * 64,
            "dist_manifest_sha256": "e" * 64,
            "artifact_evidence_sha256": "1" * 64,
            "reviewer_registry_sha256": "2" * 64,
            "policy_mode": "bootstrap_founder_plus_security",
            "intake_status": "paused",
            "release_pr_repo": "race-to-zero/race-to-zero.github.io",
            "release_pr_number": 1,
            "authorized_human_reviewers": [
                {
                    "github_login": "reviewer-a",
                    "github_user_id": 123456,
                    "org_id": "independent-org-a",
                },
                {
                    "github_login": "reviewer-b",
                    "github_user_id": 654321,
                    "org_id": "independent-org-b",
                },
            ],
            "test_evidence_sha256": "f" * 64,
            "created_utc": "2026-12-28T15:35:00Z",
            "expires_utc": "2027-01-04T15:35:00Z",
            "notes": "Stage 0 static website decision template test.",
        }

    def test_valid_release_decision_passes(self) -> None:
        validate_against_schema(self.valid_decision, self.schema)

    def test_invalid_release_decisions_rejected(self) -> None:
        # Short SHA
        with self.assertRaises(ValidationError):
            validate_against_schema(
                dict(self.valid_decision, eng_repo_commit_sha="abcd1234"),
                self.schema,
            )
        # Null artifact_tar_sha256 rejected (must bind exact archive)
        with self.assertRaises(ValidationError):
            validate_against_schema(
                dict(self.valid_decision, artifact_tar_sha256=None),
                self.schema,
            )
        # Missing required field
        missing = dict(self.valid_decision)
        missing.pop("dist_manifest_sha256")
        with self.assertRaises(ValidationError):
            validate_against_schema(missing, self.schema)
        # github_user_id: 0 rejected
        bad_reviewer = dict(
            self.valid_decision,
            authorized_human_reviewers=[
                {
                    "github_login": "reviewer-a",
                    "github_user_id": 0,
                    "org_id": "independent-org-a",
                }
            ],
        )
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_reviewer, self.schema)
        # Unknown extra property (including self-referential approval_pr_head_sha) rejected
        with self.assertRaises(ValidationError):
            validate_against_schema(
                dict(self.valid_decision, extra_field=True),
                self.schema,
            )
        with self.assertRaises(ValidationError):
            validate_against_schema(
                dict(self.valid_decision, approval_pr_head_sha="9" * 40),
                self.schema,
            )
        with self.assertRaises(ValidationError):
            validate_against_schema(
                dict(self.valid_decision, policy_mode="invalid_mode"),
                self.schema,
            )


if __name__ == "__main__":
    unittest.main()
