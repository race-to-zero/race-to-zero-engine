# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for Lean toolchain continuity registry and historical replay fail-closed guards."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay  # noqa: E402

REGISTRY_PATH = REPO_ROOT / "checkers" / "lean" / "toolchain_registry.json"
TOOLCHAIN_FILE = REPO_ROOT / "checkers" / "lean" / "lean-toolchain"
EXPECTED_V414_SHA256 = "320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a"


class TestLeanToolchainContinuity(unittest.TestCase):
    def test_repo_toolchain_remains_pinned_to_v414(self) -> None:
        self.assertEqual(TOOLCHAIN_FILE.read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.14.0")

    def test_registry_pins_and_convergence_record(self) -> None:
        reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        self.assertEqual(reg["schema_version"], "rtz-lean-toolchain-registry-v1")
        self.assertEqual(reg["active_toolchain"], "leanprover/lean4:v4.14.0")
        self.assertFalse(reg["silent_migration_allowed"])

        by_tc = {e["toolchain"]: e for e in reg["epochs"]}
        self.assertIn("leanprover/lean4:v4.14.0", by_tc)
        self.assertIn("leanprover/lean4:v4.36.0", by_tc)

        e14 = by_tc["leanprover/lean4:v4.14.0"]
        self.assertEqual(e14["tarball_sha256"], EXPECTED_V414_SHA256)
        self.assertFalse(e14["silent_migration_allowed"])
        self.assertTrue(e14["historical_replay_required"])
        self.assertEqual(e14["verified_theorem_count"], 62)

        e36 = by_tc["leanprover/lean4:v4.36.0"]
        self.assertFalse(e36["silent_migration_allowed"])
        conv = e36["convergence_test_result"]
        self.assertEqual(conv["lake_build_exit_code"], 1)
        self.assertEqual(conv["total_compile_errors"], 13)
        self.assertEqual(len(conv["modules_failed"]), 4)
        self.assertEqual(len(conv["modules_built_cleanly"]), 2)

    def test_resolve_historical_toolchain_exact_match_and_fail_closed(self) -> None:
        ok = replay.resolve_historical_toolchain("leanprover/lean4:v4.14.0")
        self.assertEqual(ok["toolchain"], "leanprover/lean4:v4.14.0")
        self.assertEqual(ok["tarball_sha256"], EXPECTED_V414_SHA256)
        self.assertFalse(ok["silent_migration_allowed"])
        self.assertTrue(ok["requires_exact_toolchain"])
        self.assertTrue(ok["matched_active"])

        # Exact match against v4.36.0 works when active_toolchain is explicitly v4.36.0.
        ok36 = replay.resolve_historical_toolchain(
            "leanprover/lean4:v4.36.0",
            active_toolchain="leanprover/lean4:v4.36.0",
        )
        self.assertEqual(ok36["lean_version"], "4.36.0")

        # Mismatches MUST fail closed (no silent migration in either direction!).
        with self.assertRaises(replay.HistoricalToolchainError):
            replay.resolve_historical_toolchain(
                "leanprover/lean4:v4.14.0",
                active_toolchain="leanprover/lean4:v4.36.0",
            )
        with self.assertRaises(replay.HistoricalToolchainError):
            replay.resolve_historical_toolchain(
                "leanprover/lean4:v4.36.0",
                active_toolchain="leanprover/lean4:v4.14.0",
            )

        # allow_silent_migration=True is unconditionally rejected.
        with self.assertRaises(replay.HistoricalToolchainError):
            replay.resolve_historical_toolchain(
                "leanprover/lean4:v4.14.0",
                allow_silent_migration=True,
            )

        # Unknown toolchain fails closed.
        with self.assertRaises(replay.HistoricalToolchainError):
            replay.resolve_historical_toolchain("leanprover/lean4:v9.99.0")

    def test_existing_replay_api_preserved(self) -> None:
        self.assertTrue(callable(replay.verify_payload_bytes))
        self.assertIn("isolation_policy", replay.verify_payload_bytes.__code__.co_varnames)


if __name__ == "__main__":
    unittest.main()
