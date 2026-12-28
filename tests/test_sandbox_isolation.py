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
from checkers import pipeline, replay, semantic  # noqa: E402
from checkers.bean import sbean  # noqa: E402
from pipeline import boundaries, engine, flags, network  # noqa: E402
from security import sandbox  # noqa: E402
from transparency import bundle as t_bundle  # noqa: E402
from worker import session as worker_session  # noqa: E402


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

    def test_symlink_escape_and_toolchain_bind_guards(self) -> None:
        """L-09: symlinks escaping into forbidden prefixes must be rejected."""
        with tempfile.TemporaryDirectory() as td:
            link_home = pathlib.Path(td) / "escape_home"
            link_home.symlink_to("/home")
            with self.assertRaises(ValueError):
                sandbox._validate_extra_ro_bind(str(link_home))
            with self.assertRaises(ValueError):
                sandbox.build_sandbox_command(
                    ["/usr/bin/true"], workdir=pathlib.Path(td), extra_ro_binds=[str(link_home)]
                )
            # Trusted toolchain mounts must reject /home root, non-/opt target, and sensitive subdirs.
            for bad_src, bad_dst in (
                ("/home", "/opt/bad"),
                (str(pathlib.Path.home()), "/opt/bad"),
                (str(link_home), "/opt/bad"),
                ("/usr", "/etc/shadow"),
                ("/usr", "/opt/../usr"),
            ):
                with self.assertRaises(ValueError):
                    sandbox._validate_trusted_toolchain_bind(bad_src, bad_dst)

    def test_fail_closed_when_cgroup_v2_unavailable_and_required(self) -> None:
        """L-09: require_cgroup_limits=True and RTZ_PRODUCTION_ISOLATION=1 must fail closed."""
        no_cg_caps = {
            "bwrap": True,
            "bwrap_path": "/usr/bin/bwrap",
            "unshare": True,
            "unshare_path": "/usr/bin/unshare",
            "systemd_run_cgroup_v2": False,
            "systemd_run_path": None,
            "rlimit_cpu": True,
            "rlimit_fsize": True,
            "hard_network_isolation": True,
            "hard_fs_isolation": True,
            "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_cg_caps):
            r1 = sandbox.run_isolated_cpu_command(
                ["/usr/bin/python3", "-c", "raise RuntimeError('must not execute')"],
                require_hard_isolation=True,
                require_cgroup_limits=True,
            )
        self.assertEqual(r1.status, "unavailable")
        self.assertFalse(r1.executed)
        self.assertIn("cgroup_v2_limits_unavailable", r1.reason or "")

        with mock.patch.dict(os.environ, {"RTZ_PRODUCTION_ISOLATION": "1"}):
            self.assertTrue(sandbox.is_production_isolation_required())
            with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_cg_caps):
                r2 = sandbox.run_isolated_cpu_command(
                    ["/usr/bin/python3", "-c", "raise RuntimeError('must not execute')"],
                    require_hard_isolation=True,
                )
        self.assertEqual(r2.status, "unavailable")
        self.assertFalse(r2.executed)
        self.assertIn("cgroup_v2_limits_unavailable", r2.reason or "")

    def test_entry_points_fail_closed_when_sandbox_unavailable(self) -> None:
        """P0.3: replay, verify_sbean_strict, and worker.session fail closed without sandbox."""
        no_caps = {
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
        n03_payload = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[0,2,6,3,4,7,1,5]}}'
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_caps):
            rec = replay.verify_payload_bytes(n03_payload, require_hard_isolation=True)
        self.assertFalse(rec["accepted"])
        self.assertIn("sandbox_unavailable", rec["error"] or "")

        minimal_sbean = (
            "#@sbean version=1\n#@kind bean\n#@race M03\n#@spec_version 1\n#@parent none\n"
            "bean f(x: i32[1, 1]) -> (y: i32[1, 1]) { y[0, 0] := x[0, 0] }\n"
        )
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_caps):
            sb_res = sbean.verify_sbean_strict(minimal_sbean, require_hard_isolation=True)
        self.assertEqual(sb_res["status"], "unavailable")
        self.assertFalse(sb_res["verified"])
        self.assertIn("sandbox_unavailable", sb_res["reason"])

        with tempfile.TemporaryDirectory() as td:
            with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_caps):
                w_res = worker_session.run_verify_session(
                    state_dir=td,
                    production_isolation=True,
                )
        self.assertEqual(w_res["status"], "sandbox_unavailable")
        self.assertIn("hard_cgroup_limits", w_res["missing_isolation"])
        self.assertIn("hard_network_isolation", w_res["missing_isolation"])
        self.assertEqual(w_res["isolation_receipt"]["sandbox_status"], "unavailable")

    def test_production_isolation_policy_locks_flags_and_propagates_all_8_modules(self) -> None:
        """Wave C1: production_isolation_policy locks require_* and never degrades even with env unset."""
        pol = sandbox.production_isolation_policy()
        self.assertEqual(pol.mode, "production")
        self.assertTrue(pol.require_hard_isolation)
        self.assertTrue(pol.require_cgroup_limits)
        self.assertTrue(pol.require_network_isolation)
        self.assertTrue(pol.require_fs_isolation)
        with self.assertRaises(ValueError):
            sandbox.IsolationPolicy(mode="production", require_cgroup_limits=False)
        with self.assertRaises(ValueError):
            sandbox.IsolationPolicy(mode="production", require_network_isolation=False)

        no_cg_caps = {
            "bwrap": True, "bwrap_path": "/usr/bin/bwrap",
            "unshare": True, "unshare_path": "/usr/bin/unshare",
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": True, "hard_fs_isolation": True, "hard_cgroup_limits": False,
        }
        cand_path = REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean"
        cand_bytes = cand_path.read_bytes()
        n03_bytes = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[0,2,6,3,4,7,1,5]}}'
        bnd = t_bundle.build_verification_bundle(cand_bytes, discovery_id="RTZ-C1-NEG", incumbent_cost=80, replay_lean=False)

        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("RTZ_PRODUCTION_ISOLATION", None)
            with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_cg_caps):
                # 1. sandbox.run_isolated_cpu_command
                r_sb = sandbox.run_isolated_cpu_command(["/usr/bin/true"], isolation_policy=pol)
                self.assertEqual(r_sb.status, "unavailable")
                self.assertEqual(r_sb.isolation_receipt.sandbox_status, "unavailable")
                # 2. checkers.replay
                r_rep = replay.verify_payload_bytes(n03_bytes, isolation_policy=pol)
                self.assertFalse(r_rep["accepted"])
                self.assertEqual(r_rep["isolation_receipt"]["sandbox_status"], "unavailable")
                # 3. checkers.semantic
                r_sem = semantic.verify_m03_sbean_semantics(cand_bytes, replay_lean=True, isolation_policy=pol)
                self.assertEqual(r_sem.status, "failed")
                self.assertEqual(r_sem.isolation_receipt["sandbox_status"], "unavailable")
                # 4. checkers.pipeline
                r_pipe = pipeline.run_sbean_pipeline(cand_bytes, incumbent_cost=80, replay_lean=True, isolation_policy=pol)
                self.assertFalse(r_pipe["eligible_for_record"])
                self.assertEqual(r_pipe["isolation_receipt"]["sandbox_status"], "unavailable")
                # 5. checkers.bean.sbean.verify_sbean_strict
                r_sbean = sbean.verify_sbean_strict(cand_bytes, isolation_policy=pol)
                self.assertEqual(r_sbean["status"], "unavailable")
                self.assertEqual(r_sbean["isolation_receipt"]["sandbox_status"], "unavailable")
                # 6. worker.session
                with tempfile.TemporaryDirectory() as td:
                    r_work = worker_session.run_verify_session(state_dir=td, isolation_policy=pol)
                self.assertEqual(r_work["status"], "sandbox_unavailable")
                self.assertEqual(r_work["isolation_receipt"]["sandbox_status"], "unavailable")
                # 7. transparency.bundle
                r_bnd = t_bundle.verify_bundle_offline(bnd, replay_lean=True, isolation_policy=pol)
                self.assertEqual(r_bnd["status"], "failed")
                self.assertEqual(r_bnd["isolation_receipt"]["sandbox_status"], "unavailable")
                # 8. pipeline.engine
                r_eng = engine.verify_m03_sbean_independently(cand_bytes, incumbent_cost=80, isolation_policy=pol)
                self.assertEqual(r_eng["status"], "unavailable")
                self.assertFalse(r_eng["proof_verified"])
                self.assertEqual(r_eng["isolation_receipt"]["sandbox_status"], "unavailable")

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

    def test_live_sandboxed_lean_replay_n03(self) -> None:
        self._require_bwrap()
        import shutil
        if not (shutil.which("lake") or (pathlib.Path.home() / ".elan" / "bin" / "lake").is_file()):
            self.skipTest("Lean 4 toolchain (lake) not installed in this environment")
        n03_payload = b'{"race_id":"demo-spmv","spec_version":1,"plan":{"order":[0,2,6,3,4,7,1,5]}}'
        rec = replay.verify_payload_bytes(
            n03_payload,
            require_hard_isolation=True,
            require_cgroup_limits=bool(self.caps["hard_cgroup_limits"]),
        )
        self.assertTrue(rec["accepted"], msg=f"receipt={rec}")
        self.assertEqual(rec["cost"], 12)
        self.assertEqual(rec["theorem"], "RaceToZero.N03.checkN03_full_sound")
        self.assertEqual(rec["isolation_receipt"]["sandbox_status"], "enforced")

    def test_live_production_isolation_m03_across_worker_pipeline_and_engine(self) -> None:
        self._require_bwrap()
        import shutil
        if not (shutil.which("lake") or (pathlib.Path.home() / ".elan" / "bin" / "lake").is_file()):
            msg = "skipped_live_test_does_not_satisfy_production_readiness: Lean 4 toolchain (lake) not installed in this environment"
            if os.environ.get("RTZ_REQUIRE_LEAN") == "1":
                self.fail(msg)
            self.skipTest(msg)
        if not self.caps["hard_cgroup_limits"]:
            self.skipTest("skipped_live_test_does_not_satisfy_production_readiness: cgroups v2 unavailable")
        pol = sandbox.production_isolation_policy()
        cand_path = REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean"
        with tempfile.TemporaryDirectory() as td:
            w_res = worker_session.run_verify_session(
                targets=[cand_path],
                replay_lean=True,
                state_dir=td,
                isolation_policy=pol,
            )
        self.assertEqual(w_res["status"], "passed", w_res)
        self.assertEqual(w_res["isolation_receipt"]["sandbox_status"], "enforced")
        self.assertTrue(w_res["isolation_receipt"]["enforced_isolation"]["network_namespace"])
        self.assertTrue(w_res["isolation_receipt"]["enforced_isolation"]["systemd_run_cgroup_v2"])

    def test_strict_policy_and_capability_type_audit(self) -> None:
        """Wave 1C: reject null, non-bool, NaN/Infinity, and bool-as-int in sandbox APIs."""
        for bad_flag in (None, "false", "true", 1, 0):
            for field in (
                "require_hard_isolation",
                "require_cgroup_limits",
                "require_network_isolation",
                "require_fs_isolation",
            ):
                with self.assertRaises(ValueError):
                    sandbox.IsolationPolicy(mode="production", **{field: bad_flag})  # type: ignore[arg-type]
                with self.assertRaises(ValueError):
                    sandbox.IsolationPolicy(mode="development", **{field: bad_flag})  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                sandbox.run_isolated_cpu_command(["/usr/bin/true"], require_hard_isolation=bad_flag)  # type: ignore[arg-type]
            if bad_flag is not None:
                with self.assertRaises(ValueError):
                    sandbox.run_isolated_cpu_command(["/usr/bin/true"], require_cgroup_limits=bad_flag)  # type: ignore[arg-type]

        for bad_num in (True, False, float("nan"), float("inf"), None, 0, -1):
            for field in ("memory_max_mb", "cpu_seconds", "pids_max", "fsize_mb", "wall_timeout_seconds"):
                with self.assertRaises(ValueError):
                    sandbox.IsolationPolicy(mode="development", **{field: bad_num})  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                sandbox.run_isolated_cpu_command(["/usr/bin/true"], timeout_seconds=bad_num, require_hard_isolation=False)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory() as td:
            for bad_num in (True, False, float("nan"), float("inf"), 0):
                with self.assertRaises(ValueError):
                    sandbox.build_sandbox_command(["/usr/bin/true"], workdir=pathlib.Path(td), memory_max_mb=bad_num)  # type: ignore[arg-type]
                with self.assertRaises(ValueError):
                    sandbox.build_sandbox_command(["/usr/bin/true"], workdir=pathlib.Path(td), tasks_max=bad_num)  # type: ignore[arg-type]

        # Non-bool truthy values ("false", "true", 1) in capability dict MUST fail closed!
        spoofed_caps = {
            "bwrap": "false",
            "unshare": 1,
            "systemd_run_cgroup_v2": "true",
            "rlimit_cpu": 1,
            "rlimit_fsize": "true",
            "hard_network_isolation": "false",
            "hard_fs_isolation": 1,
            "hard_cgroup_limits": "true",
        }
        receipt = sandbox.evaluate_isolation_policy(sandbox.production_isolation_policy(), spoofed_caps)
        self.assertEqual(receipt.sandbox_status, "unavailable")
        self.assertFalse(any(receipt.available_isolation.values()))
        self.assertFalse(any(receipt.enforced_isolation.values()))

    def test_four_state_sandbox_assurance_summary(self) -> None:
        # Audit default leaves unit_tests_passed & live_isolation_test_passed honestly None.
        fake_caps_ok = {
            "bwrap": True,
            "systemd_run_cgroup_v2": True,
            "hard_network_isolation": True,
            "hard_fs_isolation": True,
            "hard_cgroup_limits": True,
        }
        s_probe = sandbox.sandbox_assurance_summary(caps=fake_caps_ok)
        self.assertTrue(s_probe["sandbox_implementation_present"])
        self.assertIsNone(s_probe["sandbox_unit_tests_passed"])
        self.assertTrue(s_probe["live_isolation_demonstrated"])
        self.assertIsNone(s_probe["live_isolation_test_passed"])
        self.assertEqual(s_probe["live_isolation_basis"], "os_primitives_live_probe")
        self.assertFalse(s_probe["production_host_approved"])
        self.assertEqual(len(s_probe["remaining_stage1_requirements"]), 5)

        fake_caps_down = {k: False for k in fake_caps_ok}
        s_down = sandbox.sandbox_assurance_summary(caps=fake_caps_down)
        self.assertFalse(s_down["live_isolation_demonstrated"])
        self.assertFalse(s_down["os_primitives_ready"])
        self.assertFalse(s_down["production_host_approved"])

        s_explicit = sandbox.sandbox_assurance_summary(
            unit_tests_passed=True,
            live_isolation_verified=False,
            caps=fake_caps_ok,
        )
        self.assertTrue(s_explicit["sandbox_unit_tests_passed"])
        self.assertFalse(s_explicit["live_isolation_demonstrated"])
        self.assertFalse(s_explicit["live_isolation_test_passed"])
        self.assertEqual(s_explicit["live_isolation_basis"], "explicit_live_isolation_verification")

        with self.assertRaises(ValueError):
            sandbox.sandbox_assurance_summary(unit_tests_passed="true")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sandbox.sandbox_assurance_summary(live_isolation_verified=1)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
