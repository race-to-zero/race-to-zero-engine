# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Always-on and host-gated live tests for disposable CPU isolation sandbox and control audit."""

from __future__ import annotations

import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import bench  # noqa: E402
from pipeline import boundaries, engine, flags, network  # noqa: E402
from security import sandbox  # noqa: E402


class TestSandboxAlwaysOn(unittest.TestCase):
    """Deterministic unit & control-audit tests that run on every CI runner."""

    def test_capability_probe_schema(self) -> None:
        caps = sandbox.probe_sandbox_capabilities()
        for key in (
            "bwrap",
            "unshare",
            "systemd_run_cgroup_v2",
            "rlimit_cpu",
            "rlimit_fsize",
            "hard_network_isolation",
            "hard_fs_isolation",
            "hard_cgroup_limits",
        ):
            self.assertIn(key, caps)
            self.assertIsInstance(caps[key], bool)

    def test_build_sandbox_command_strips_home_and_secrets(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            argv = sandbox.build_sandbox_command(
                ["/usr/bin/python3", "-c", "print(1)"],
                workdir=pathlib.Path(td),
            )
            self.assertIn("--unshare-all", argv)
            self.assertIn("--die-with-parent", argv)
            self.assertIn("--clearenv", argv)
            self.assertNotIn("/home", argv)
            self.assertNotIn("/root", argv)
            self.assertFalse(any(".git" in a for a in argv))
            self.assertIn("MemoryMax=512M", argv)
            self.assertIn("TasksMax=32", argv)

            # Sensitive bind paths & secret env keys MUST be rejected!
            for bad_bind in ("/home/hilbert", "/root/.ssh", "/tmp/repo/.git"):
                with self.assertRaises(ValueError):
                    sandbox.build_sandbox_command(
                        ["/usr/bin/true"], workdir=pathlib.Path(td), extra_ro_binds=[bad_bind]
                    )
            for bad_env in ("GITHUB_TOKEN", "AWS_SECRET_KEY", "SIGNING_KEY"):
                with self.assertRaises(ValueError):
                    sandbox.build_sandbox_command(
                        ["/usr/bin/true"], workdir=pathlib.Path(td), extra_env={bad_env: "nope"}
                    )

    def test_fail_closed_when_bwrap_unavailable(self) -> None:
        fake_caps = {
            "bwrap": False,
            "bwrap_path": None,
            "unshare": False,
            "unshare_path": None,
            "systemd_run_cgroup_v2": False,
            "systemd_run_path": None,
            "rlimit_cpu": True,
            "rlimit_fsize": True,
            "hard_network_isolation": False,
            "hard_fs_isolation": False,
            "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=fake_caps):
            res = sandbox.run_isolated_cpu_command(
                ["/usr/bin/python3", "-c", "raise RuntimeError('must never execute')"],
                require_hard_isolation=True,
            )
        self.assertEqual(res.status, "unavailable")
        self.assertFalse(res.executed)
        self.assertIsNone(res.returncode)
        self.assertIn("unavailable", (res.reason or "").lower())

    def test_workdir_traversal_rejected(self) -> None:
        res = sandbox.run_isolated_cpu_command(
            ["/usr/bin/true"],
            workdir_files={"../../escape.txt": b"nope"},
            require_hard_isolation=False,
        )
        self.assertEqual(res.status, "rejected")
        self.assertFalse(res.executed)

    def test_entry_point_control_audit(self) -> None:
        """Audit pipeline, flags, boundaries, bench, and network entry-point controls."""
        # 1. Production autonomy flags default False.
        self.assertFalse(flags.AUTONOMOUS_PIPELINE_ENABLED)
        self.assertFalse(flags.AUTONOMOUS_INTAKE_ENABLED)
        self.assertFalse(flags.AUTONOMOUS_PUBLICATION_ENABLED)
        self.assertFalse(flags.AUTONOMOUS_GPU_DISPATCH_ENABLED)
        cfg = flags.default_production_config()
        self.assertFalse(cfg.pipeline_enabled)
        self.assertFalse(cfg.gpu_dispatch_enabled)

        # 2. GPU dispatch disabled by default.
        self.assertFalse(bench.DEFAULT_DISPATCH_ENABLED)

        # 3. AutonomousPipeline refuses live execution with default flags or repo root.
        with self.assertRaises(engine.PipelineDisabledError):
            engine.AutonomousPipeline(cfg)
        with self.assertRaises(engine.PipelineDisabledError):
            engine.AutonomousPipeline(cfg, simulation_mode=True, root_dir=REPO_ROOT)

        # 4. Data-only boundary blocks code/workflows/protected paths.
        bad = boundaries.validate_publication_changeset(
            {"security/sandbox.py": b"# evil"}, actor_role=boundaries.BOT_DATA_PUBLISHER
        )
        self.assertFalse(bad["ok"])

        # 5. All 5 network roles forbid admin bypass, arbitrary code, shared secrets, public runners.
        for role in network.NETWORK_ROLES.values():
            self.assertFalse(role.admin_bypass)
            self.assertFalse(role.allows_arbitrary_code)
            self.assertFalse(role.uses_shared_secret)
            self.assertFalse(role.public_self_hosted_runner)
            self.assertFalse(role.privileged_issue_workflow)


class TestSandboxLiveIsolation(unittest.TestCase):
    """Live OS isolation tests; skipTest ONLY if host lacks bwrap userns support."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.caps = sandbox.probe_sandbox_capabilities()

    def _require_bwrap(self) -> None:
        if not self.caps["bwrap"]:
            self.skipTest("bwrap user namespace isolation unavailable on this host")

    def test_live_network_fs_env_isolation_and_cleanup(self) -> None:
        self._require_bwrap()
        probe_script = (
            "import os, socket, json\n"
            "s = socket.socket()\n"
            "net_err = s.connect_ex(('1.1.1.1', 80))\n"
            "s.close()\n"
            "print(json.dumps({\n"
            "  'home_exists': os.path.exists('/home'),\n"
            "  'cwd': os.getcwd(),\n"
            "  'work_file': open('/work/input.txt').read(),\n"
            "  'secret_present': 'RTZ_TEST_SECRET' in os.environ,\n"
            "  'gh_token_present': 'GITHUB_TOKEN' in os.environ,\n"
            "  'net_err': net_err,\n"
            "}))\n"
        )
        with mock.patch.dict(os.environ, {"RTZ_TEST_SECRET": "top-secret", "GITHUB_TOKEN": "fake-tok"}):
            res = sandbox.run_isolated_cpu_command(
                ["/usr/bin/python3", "-c", probe_script],
                workdir_files={"input.txt": "hello-isolated"},
                timeout_seconds=10,
                cpu_seconds=5,
                memory_max_mb=128,
                tasks_max=16,
                require_hard_isolation=True,
            )
        self.assertEqual(res.status, "completed", msg=f"stderr={res.stderr} reason={res.reason}")
        self.assertTrue(res.isolation_used["bwrap"])
        import json
        info = json.loads(res.stdout.strip())
        self.assertFalse(info["home_exists"])
        self.assertEqual(info["cwd"], "/work")
        self.assertEqual(info["work_file"], "hello-isolated")
        self.assertFalse(info["secret_present"])
        self.assertFalse(info["gh_token_present"])
        self.assertNotEqual(info["net_err"], 0)
        self.assertEqual(info["net_err"], 101)  # ENETUNREACH

        # Verify disposable temp workdir path is gone!
        bind_idx = res.command.index("--bind")
        host_tmp = pathlib.Path(res.command[bind_idx + 1])
        self.assertFalse(host_tmp.exists())

        if self.caps["systemd_run_cgroup_v2"]:
            self.assertTrue(res.isolation_used["systemd_run_cgroup_v2"])

    def test_live_timeout_kills_runaway_process(self) -> None:
        self._require_bwrap()
        res = sandbox.run_isolated_cpu_command(
            ["/usr/bin/python3", "-c", "import time; time.sleep(30)"],
            timeout_seconds=1,
            cpu_seconds=5,
            memory_max_mb=128,
            tasks_max=16,
            require_hard_isolation=True,
        )
        self.assertEqual(res.status, "timeout")
        self.assertTrue(res.executed)
        self.assertIn("timed out", (res.reason or "").lower())


if __name__ == "__main__":
    unittest.main()
