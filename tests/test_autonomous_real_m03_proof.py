# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Live end-to-end test running real Lean 4.14.0 M03 proof replay in AutonomousPipeline."""

from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline.engine import verify_m03_sbean_independently
from pipeline.scale_sim import run_real_m03_proof_demo
from security import sandbox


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

    @unittest.skipUnless(_lean_available(), "Lean binary absent on this runner")
    def test_live_sandboxed_m03_replay_and_fail_closed(self) -> None:
        base_bytes = (REPO_ROOT / "challenges" / "M03" / "v1" / "baseline.sbean").read_bytes()
        cand_bytes = (REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean").read_bytes()
        wrong_bytes = (REPO_ROOT / "challenges" / "M03" / "v1" / "tests" / "wrong_math.sbean").read_bytes()
        pol = sandbox.production_isolation_policy()

        # Mocked unavailable bwrap -> fail closed (status="unavailable", proof_verified=False).
        no_bwrap = {
            "bwrap": False, "bwrap_path": None, "unshare": False, "unshare_path": None,
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": False, "hard_fs_isolation": False, "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_bwrap):
            r_nb = verify_m03_sbean_independently(cand_bytes, incumbent_cost=80, isolation_policy=pol)
        self.assertEqual(r_nb["status"], "unavailable")
        self.assertFalse(r_nb["proof_verified"])
        self.assertFalse(r_nb["sandbox_used"])
        self.assertEqual(r_nb["isolation_receipt"]["sandbox_status"], "unavailable")

        # Mocked unavailable systemd-run cgroups v2 -> fail closed (status="unavailable", proof_verified=False).
        no_cg = {
            "bwrap": True, "bwrap_path": "/usr/bin/bwrap", "unshare": True, "unshare_path": "/usr/bin/unshare",
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": True, "hard_fs_isolation": True, "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_cg):
            r_ncg = verify_m03_sbean_independently(cand_bytes, incumbent_cost=80, isolation_policy=pol)
        self.assertEqual(r_ncg["status"], "unavailable")
        self.assertFalse(r_ncg["proof_verified"])
        self.assertFalse(r_ncg["sandbox_used"])
        self.assertEqual(r_ncg["isolation_receipt"]["sandbox_status"], "unavailable")

        # Live sandboxed M03 replay inside bwrap + cgroups v2!
        caps = sandbox.probe_sandbox_capabilities()
        if not (caps["hard_fs_isolation"] and caps["hard_network_isolation"] and caps["hard_cgroup_limits"]):
            self.skipTest(sandbox.SKIPPED_LIVE_TEST_NOTE)

        r_base = verify_m03_sbean_independently(base_bytes, incumbent_cost=None, use_sandbox=True)
        self.assertEqual(r_base["status"], "proved", r_base)
        self.assertTrue(r_base["proof_verified"])
        self.assertTrue(r_base["sandbox_used"])
        self.assertEqual(r_base["cost"], 80)
        self.assertEqual(r_base["isolation_receipt"]["sandbox_status"], "enforced")

        r_cand = verify_m03_sbean_independently(cand_bytes, incumbent_cost=80, isolation_policy=pol)
        self.assertEqual(r_cand["status"], "proved", r_cand)
        self.assertTrue(r_cand["proof_verified"])
        self.assertTrue(r_cand["strict_improvement"])
        self.assertTrue(r_cand["sandbox_used"])
        self.assertEqual(r_cand["cost"], 48)
        self.assertEqual(r_cand["isolation_receipt"]["sandbox_status"], "enforced")
        self.assertTrue(r_cand["isolation_receipt"]["enforced_isolation"]["network_namespace"])
        self.assertTrue(r_cand["isolation_receipt"]["enforced_isolation"]["systemd_run_cgroup_v2"])

        r_wrong = verify_m03_sbean_independently(wrong_bytes, incumbent_cost=80, isolation_policy=pol)
        self.assertEqual(r_wrong["status"], "failed", r_wrong)
        self.assertFalse(r_wrong["proof_verified"])
        self.assertFalse(r_wrong["semantic_proved"])
        self.assertTrue(r_wrong["sandbox_used"])
        self.assertEqual(r_wrong["isolation_receipt"]["sandbox_status"], "enforced")


if __name__ == "__main__":
    unittest.main()
