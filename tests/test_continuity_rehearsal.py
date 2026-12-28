# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the 10-scenario disaster-recovery rehearsal and 5 honest readiness tiers."""

from __future__ import annotations

import hashlib
import io
import json
import os
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from security.continuity_rehearsal import (
    PINNED_LEAN_TARBALL_NAME,
    PINNED_LEAN_TARBALL_SHA256,
    READINESS_TIER_NAMES,
    REHEARSAL_BANNER,
    REQUIRED_SCENARIO_IDS,
    main as rehearsal_main,
    run_all_continuity_rehearsals,
    verify_offline_lean_archive,
)

REQUIRED_METRIC_KEYS = (
    "scenario_id",
    "reconstructed",
    "recovery_time_seconds",
    "missing_dependencies",
    "historical_proof_reproducible",
    "ledger_leaderboard_consistent",
    "remaining_founder_dependencies",
    "unsupported_recovery_paths",
    "readiness_class",
    "readiness_tier",
    "status",
)


class TestContinuityRehearsal(unittest.TestCase):
    def test_all_ten_scenarios_and_five_honest_readiness_tiers(self) -> None:
        env = dict(os.environ)
        env.pop("RTZ_OFFLINE_ARCHIVE_DIR", None)
        with patch.dict(os.environ, env, clear=True):
            report = run_all_continuity_rehearsals()

        self.assertEqual(report["banner"], REHEARSAL_BANNER)
        tiers = report["readiness_tiers"]
        self.assertEqual(tuple(tiers.keys()), READINESS_TIER_NAMES)
        self.assertEqual(len(tiers), 5)

        # Without RTZ_OFFLINE_ARCHIVE_DIR, clean environment offline reconstruction MUST NOT claim operational!
        clean = tiers["clean_environment_offline_reconstruction"]
        self.assertFalse(clean["operational"])
        self.assertFalse(clean["reconstructed"])
        self.assertEqual(clean["readiness_class"], "unprovisioned")
        self.assertEqual(clean["status"], "DEGRADED_FAIL_CLOSED")
        self.assertIn("authenticated_lean_4_14_0_tarball_not_locally_cached", clean["missing_dependencies"])

        # Tier 2 (cached copy without .lake) also honestly unprovisioned without tarball.
        cached = tiers["cached_dependency_reconstruction"]
        self.assertFalse(cached["operational"])
        self.assertFalse(cached["reconstructed"])
        self.assertFalse(cached["has_prebuilt_lake_artifacts"])
        self.assertEqual(cached["readiness_class"], "unprovisioned")

        # Tiers 4 & 5 honestly unprovisioned / blocked.
        self.assertEqual(tiers["independent_external_mirror_recovery"]["readiness_class"], "unprovisioned")
        self.assertFalse(tiers["independent_external_mirror_recovery"]["operational"])
        self.assertEqual(tiers["production_disaster_recovery"]["readiness_class"], "unprovisioned_blocked")
        self.assertFalse(tiers["production_disaster_recovery"]["operational"])

        # Tier 1 genuinely operational when Lean 4.14.0 lake is present (or RTZ_REQUIRE_LEAN=1).
        t1 = tiers["existing_installation_offline_replay"]
        if os.environ.get("RTZ_REQUIRE_LEAN") == "1":
            self.assertTrue(t1["operational"], t1)
            self.assertTrue(t1["lean_replay"]["n03_ok"])
            self.assertTrue(t1["lean_replay"]["m03_ok"])

        rows = report["continuity_readiness_matrix"]
        self.assertEqual(len(rows), 10)
        self.assertEqual(tuple(r["scenario_id"] for r in rows), REQUIRED_SCENARIO_IDS)
        for row in rows:
            for key in REQUIRED_METRIC_KEYS:
                self.assertIn(key, row, f"{row['scenario_id']} missing {key}")
            self.assertIn(row["readiness_tier"], READINESS_TIER_NAMES)
            self.assertIn(row["readiness_class"], ("operational", "simulated", "unprovisioned"))
            self.assertIn(row["status"], ("PASS", "DEGRADED_FAIL_CLOSED"))
            self.assertIsInstance(row["recovery_time_seconds"], float)
            self.assertGreaterEqual(row["recovery_time_seconds"], 0.0)

        by_id = {r["scenario_id"]: r for r in rows}
        self.assertEqual(by_id["mirror_unavailable_or_inconsistent"]["readiness_class"], "unprovisioned")
        self.assertEqual(by_id["reviewer_registry_expiration"]["readiness_class"], "operational")
        self.assertEqual(by_id["malicious_or_stale_checkpoint"]["readiness_class"], "operational")
        self.assertFalse(by_id["clean_offline_machine_reconstruction"]["reconstructed"])
        self.assertFalse(by_id["clean_offline_machine_reconstruction"]["operational"])
        self.assertEqual(by_id["clean_offline_machine_reconstruction"]["readiness_class"], "unprovisioned")
        self.assertTrue(by_id["primary_domain_unavailable_or_compromised"]["reconstructed"])
        self.assertTrue(by_id["signing_key_loss_or_compromise"]["reconstructed"])

    def test_offline_lean_archive_verification_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_lean_arch_") as td:
            tmp = Path(td)
            # Missing archive file.
            missing = verify_offline_lean_archive(tmp)
            self.assertFalse(missing["present"])
            self.assertFalse(missing["verified"])
            self.assertEqual(missing["error"], "authenticated_lean_4_14_0_tarball_not_locally_cached")

            # Tampered archive against real pinned SHA-256 -> rejected!
            fake = tmp / PINNED_LEAN_TARBALL_NAME
            fake_bytes = b"not-a-real-lean-archive"
            fake.write_bytes(fake_bytes)
            tampered = verify_offline_lean_archive(tmp)
            self.assertTrue(tampered["present"])
            self.assertFalse(tampered["verified"])
            self.assertIn("lean_archive_sha256_mismatch", str(tampered["error"]))
            self.assertEqual(tampered["expected_sha256"], PINNED_LEAN_TARBALL_SHA256)

            # Matching SHA-256 (verified using caller-supplied test digest) -> accepted.
            good_digest = hashlib.sha256(fake_bytes).hexdigest()
            matched = verify_offline_lean_archive(tmp, expected_sha256=good_digest)
            self.assertTrue(matched["present"])
            self.assertTrue(matched["verified"])
            self.assertIsNone(matched["error"])

    def test_cli_json_exits_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rehearsal_main(["--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["summary"]["total_scenarios"], 10)
        self.assertEqual(len(parsed["readiness_tiers"]), 5)


if __name__ == "__main__":
    unittest.main()
