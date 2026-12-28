# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Live end-to-end test running real Lean 4.14.0 M03 proof replay in AutonomousPipeline."""

from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline.engine import verify_m03_sbean_independently
from pipeline.scale_sim import run_real_m03_proof_demo


def _lean_available() -> bool:
    if shutil.which("lean"):
        return True
    return (Path.home() / ".elan" / "bin" / "lean").is_file()


class TestAutonomousRealM03Proof(unittest.TestCase):
    @unittest.skipUnless(_lean_available(), "Lean binary absent on this runner")
    def test_real_m03_lean_replay_demo_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_real_m03_") as td:
            res = run_real_m03_proof_demo(td)
            self.assertTrue(res["passed"])
            self.assertEqual(res["founder_actions"], 0)

            base = res["baseline_receipt"]
            self.assertTrue(base["proof_verified"])
            self.assertEqual(base["cost"], 80)
            self.assertEqual(base["theorem"], "RaceToZero.M03.checkM03_sound")
            self.assertIn("4.14.0", str(base["lean_version"]))
            self.assertEqual(
                set(base["axioms"]),
                {"Classical.choice", "Quot.sound", "propext"},
            )
            self.assertEqual(len(str(base["receipt_sha256"])), 64)

            cand = res["candidate_48ops_receipt"]
            self.assertTrue(cand["proof_verified"])
            self.assertTrue(cand["strict_improvement"])
            self.assertEqual(cand["cost"], 48)
            self.assertEqual(cand["theorem"], "RaceToZero.M03.checkM03_sound")
            self.assertIn("4.14.0", str(cand["lean_version"]))
            self.assertEqual(
                set(cand["axioms"]),
                {"Classical.choice", "Quot.sound", "propext"},
            )
            self.assertEqual(len(str(cand["receipt_sha256"])), 64)
            self.assertNotEqual(base["receipt_sha256"], cand["receipt_sha256"])

            wrong = res["wrong_math_rejection"]
            self.assertFalse(wrong["proof_verified"])
            self.assertFalse(wrong["semantic_proved"])
            self.assertFalse(wrong["accepted"])

            dup = res["duplicate_rejection"]
            self.assertFalse(dup["accepted"])
            self.assertEqual(dup["reason_code"], "duplicate_canonical_sha256")

            eq = res["equal_cost_rejection"]
            self.assertTrue(eq["semantic_proved"])
            self.assertFalse(eq["strict_improvement"])
            self.assertFalse(eq["proof_verified"])
            self.assertEqual(eq["cost"], 48)

            inc = res["final_incumbent"]
            self.assertEqual(inc["cost"], 48)
            self.assertEqual(inc["contributor_handle"], "alice")
            self.assertGreaterEqual(res["handoffs_emitted"], 2)

            # Verify sandbox request fails closed honestly instead of silently bypassing.
            cand_bytes = (REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean").read_bytes()
            sb_res = verify_m03_sbean_independently(cand_bytes, incumbent_cost=80, use_sandbox=True)
            self.assertFalse(sb_res["proof_verified"])
            self.assertFalse(sb_res["sandbox_used"])
            self.assertIn(
                sb_res["reason"],
                {"sandbox_unavailable", "sandbox_cannot_bind_lean_under_home", "sandbox_lean_replay_not_wired"},
            )


if __name__ == "__main__":
    unittest.main()
