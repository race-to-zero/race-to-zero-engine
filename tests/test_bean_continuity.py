# SPDX-License-Identifier: Apache-2.0
"""Offline Bean continuity and fail-closed strict verification tests.

Designed to pass with 0 failures and 0 skips on BOTH:
- System Python 3.12.3 (no `bean-lang` installed)
- Conda Python 3.14.11 (`bean-lang==0.5.3` installed)
"""

from __future__ import annotations

import importlib.metadata
import importlib.util
import json
from pathlib import Path
import subprocess
import unittest
from unittest import mock

from checkers.bean.adapter import load_upstream_pins
from checkers.bean.sbean import (
    SAMPLE_SBEAN_BEAN,
    SAMPLE_SBEAN_CBEAN,
    SBeanError,
    analyze_sbean_resources,
    canonical_sbean_sha256,
    validate_sbean,
    verify_sbean_strict,
)
from search.engines import (
    CuBeansPTEMCAdapter,
    EvaluationResult,
    RandomSearch,
    SearchTask,
    make_n03_task,
)
from search.experiment import run_experiment


class TestBeanContinuity(unittest.TestCase):
    def test_upstream_pins_preserve_active_pin_and_honest_continuity_metadata(self) -> None:
        pins = load_upstream_pins()
        # Active pin must remain unchanged at bean-lang==0.5.3 / 5460ec9.
        self.assertEqual(pins["bean"]["pypi_package"], "bean-lang")
        self.assertEqual(pins["bean"]["pypi_version"], "0.5.3")
        self.assertEqual(pins["bean"]["commit"], "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7")
        self.assertEqual(pins["bean"]["required_lean_toolchain"], "leanprover/lean4:v4.36.0")

        cont = pins["offline_continuity"]
        self.assertEqual(cont["active_pin"]["pypi_version"], "0.5.3")
        self.assertEqual(cont["active_pin"]["commit"], "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7")
        # Honest unprovisioned mirrors and null wheel hash when uncached.
        self.assertEqual(cont["mirrors"], [])
        self.assertEqual(cont["mirrors_status"], "planned_unprovisioned_outside_founder_namespace")
        self.assertIsNone(cont["pypi_wheel_sha256"])

        candidates = {c["branch"]: c for c in cont["upstream_fix_candidates"]}
        self.assertIn("fix/cbean-strict-hybrid-attr", candidates)
        self.assertIn("fix/gbean-v2-preserve-int-dtype", candidates)
        self.assertTrue(candidates["fix/cbean-strict-hybrid-attr"]["local_commit"].startswith("e599c88"))
        self.assertTrue(candidates["fix/gbean-v2-preserve-int-dtype"]["local_commit"].startswith("ef63e77"))
        for cand in candidates.values():
            self.assertEqual(cand["status"], "local_only_not_upstreamed")

        policy = cont["fail_closed_policy"].lower()
        self.assertIn("fail closed", policy)
        self.assertIn("verify_leaves_strict_v1", policy)

    def test_verify_sbean_strict_fails_closed_when_bean_lang_absent(self) -> None:
        with mock.patch(
            "checkers.bean.sbean.importlib.metadata.version",
            side_effect=importlib.metadata.PackageNotFoundError("bean-lang"),
        ):
            res = verify_sbean_strict(SAMPLE_SBEAN_BEAN)
        self.assertEqual(res["status"], "unavailable")
        self.assertFalse(res["verified"])
        self.assertFalse(res["downgraded"])
        self.assertFalse(res["proof_verified"])
        self.assertIn("bean-lang==0.5.3", res["reason"])

    def test_verify_sbean_strict_fails_closed_when_bean_lean_dir_missing(self) -> None:
        res = verify_sbean_strict(SAMPLE_SBEAN_BEAN, bean_lean_dir="/nonexistent/rtz-bean/lean")
        self.assertEqual(res["status"], "unavailable")
        self.assertFalse(res["verified"])
        self.assertFalse(res["downgraded"])
        self.assertFalse(res["lean_workspace_present"])
        self.assertIn("lean/ workspace", res["reason"])

    def test_verify_sbean_strict_fails_closed_on_lean_version_mismatch(self) -> None:
        fake_probe = {
            "pinned_bean_commit": "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7",
            "pinned_bean_release": "v0.5.3",
            "pinned_bean_pypi_version": "0.5.3",
            "pinned_lean_version": "4.36.0",
            "bean_pypi_version": "0.5.3",
            "bean_version": "0.5.3",
            "beanc_path": "/fake/beanc",
            "beanc_version": "beanc 0.5.3",
            "beanc_available": True,
            "lean_path": "/fake/lean",
            "lean_version": "4.14.0",
            "lean_version_raw": "Lean (version 4.14.0)",
            "lean_matches_pin": False,
            "lean_version_mismatch": True,
            "lean_workspace_present": False,
            "lean_workspace_dir": None,
        }
        with mock.patch("checkers.bean.sbean.probe_host_toolchain", return_value=fake_probe), \
             mock.patch("checkers.bean.sbean._check_elan_toolchain_installed", return_value=False):
            res = verify_sbean_strict(SAMPLE_SBEAN_CBEAN)
        self.assertEqual(res["status"], "unavailable")
        self.assertFalse(res["verified"])
        self.assertFalse(res["downgraded"])
        self.assertTrue(res["lean_version_mismatch"])
        self.assertIn("v4.36.0", res["reason"])

    def test_verify_sbean_strict_fails_closed_on_verify_cbean_strict_attribute_error(self) -> None:
        # Always verify fail-closed handling of the upstream AttributeError via isolated worker mock.
        crash_payload = json.dumps(
            {
                "ok": False,
                "sbean_sha256": canonical_sbean_sha256(SAMPLE_SBEAN_CBEAN),
                "mode": "cbean_strict_v1",
                "theorem_name": "cbean_static_only",
                "axioms": [],
                "error": (
                    "[fwd hybrid] 'MegaHybridVerifyResult' object has no attribute "
                    "'tile_strict_v1_passed'"
                ),
                "scope": "cbean capsule strict verification",
            }
        )
        fake_proc = subprocess.CompletedProcess(
            args=[], returncode=1, stdout=crash_payload, stderr=""
        )
        with mock.patch("checkers.bean.sbean.importlib.metadata.version", return_value="0.5.3"), \
             mock.patch("checkers.bean.sbean.probe_host_toolchain", return_value={
                 "pinned_bean_commit": "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7",
                 "pinned_bean_release": "v0.5.3",
                 "pinned_lean_version": "4.36.0",
                 "bean_version": "0.5.3",
                 "beanc_available": True,
                 "lean_version": "4.36.0",
                 "lean_version_mismatch": False,
             }), \
             mock.patch("checkers.bean.sbean._check_elan_toolchain_installed", return_value=True), \
             mock.patch("checkers.bean.sbean._resolve_bean_lean_dir", return_value=Path("/tmp")), \
             mock.patch("checkers.bean.sbean.subprocess.run", return_value=fake_proc):
            res = verify_sbean_strict(SAMPLE_SBEAN_CBEAN)
        self.assertEqual(res["status"], "failed")
        self.assertFalse(res["verified"])
        self.assertFalse(res["downgraded"])
        self.assertFalse(res["proof_verified"])
        self.assertIn("tile_strict_v1_passed", res["reason"])

        # When real bean-lang==0.5.3 is installed alongside Lean v4.36.0, also confirm live fail-closed.
        if importlib.util.find_spec("bean_cbean") is not None:
            live = verify_sbean_strict(SAMPLE_SBEAN_CBEAN, timeout_s=60)
            self.assertIn(live["status"], ("failed", "unavailable"))
            self.assertFalse(live["verified"])
            self.assertFalse(live["downgraded"])

    def test_sbean_rejects_bool_as_int_null_and_non_bool_evidence_fields(self) -> None:
        # 1. capsule_json version=true (bool-as-int), format=null, metadata.is_parser_fixture="false", workspace_bytes=true / -1
        for target, replacement, label in (
            ('"version": 1', '"version": true', "version_bool"),
            ('"format": "cbean"', '"format": null', "format_null"),
            ('"is_parser_fixture": true', '"is_parser_fixture": "false"', "fixture_str_bool"),
            ('"is_parser_fixture": true', '"is_parser_fixture": 1', "fixture_int_bool"),
            ('"workspace_bytes": 0', '"workspace_bytes": true', "workspace_bool"),
            ('"workspace_bytes": 0', '"workspace_bytes": null', "workspace_null"),
            ('"workspace_bytes": 0', '"workspace_bytes": -1', "workspace_neg"),
            ('"regs_per_thread_est": 64', '"regs_per_thread_est": true', "regs_bool"),
            ('"max_iters": 1', '"max_iters": true', "max_iters_bool"),
        ):
            mutated = SAMPLE_SBEAN_CBEAN.replace(target, replacement, 1)
            self.assertNotEqual(mutated, SAMPLE_SBEAN_CBEAN, msg=f"mutation failed: {label}")
            with self.assertRaises(SBeanError, msg=label):
                validate_sbean(mutated)

        # 2. Numeric limit overrides reject bool-as-int.
        with self.assertRaises(SBeanError):
            analyze_sbean_resources(SAMPLE_SBEAN_BEAN, limits={"max_ast_nodes": True})
        with self.assertRaises(SBeanError):
            analyze_sbean_resources(SAMPLE_SBEAN_BEAN, limits={"symbolic_dim_bounds": {"B": True}})

        # 3. _validate_bean_kind / _validate_cbean_kind reject non-bool truthy within_limits="false".
        with mock.patch(
            "checkers.bean.sbean.analyze_sbean_resources",
            return_value={"within_limits": "false", "violations": ["bad"]},
        ):
            with self.assertRaises(SBeanError):
                validate_sbean(SAMPLE_SBEAN_BEAN)
            with self.assertRaises(SBeanError):
                validate_sbean(SAMPLE_SBEAN_CBEAN)

        # 4. verify_sbean_strict rejects bool timeout_s / non-bool isolation flags and malformed worker JSON.
        with self.assertRaises(ValueError):
            verify_sbean_strict(SAMPLE_SBEAN_BEAN, timeout_s=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_sbean_strict(SAMPLE_SBEAN_BEAN, require_hard_isolation="false")  # type: ignore[arg-type]

        fake_probe = {
            "pinned_bean_commit": "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7",
            "pinned_bean_release": "v0.5.3",
            "pinned_lean_version": "4.36.0",
            "bean_version": "0.5.3",
            "beanc_available": True,
            "lean_version": "4.36.0",
            "lean_version_mismatch": False,
        }
        sha = canonical_sbean_sha256(SAMPLE_SBEAN_BEAN)
        for bad_stdout in (
            json.dumps({"ok": "true", "sbean_sha256": sha, "axioms": []}),
            json.dumps({"ok": True, "sbean_sha256": sha, "axioms": "propext"}),
            json.dumps({"ok": True, "sbean_sha256": sha, "axioms": [123]}),
            f'{{"ok": true, "ok": true, "sbean_sha256": "{sha}", "axioms": []}}',
            f'{{"ok": true, "sbean_sha256": "{sha}", "axioms": [], "score": NaN}}',
        ):
            fake_proc = subprocess.CompletedProcess(args=[], returncode=0, stdout=bad_stdout, stderr="")
            with mock.patch("checkers.bean.sbean.importlib.metadata.version", return_value="0.5.3"), \
                 mock.patch("checkers.bean.sbean.probe_host_toolchain", return_value=fake_probe), \
                 mock.patch("checkers.bean.sbean._check_elan_toolchain_installed", return_value=True), \
                 mock.patch("checkers.bean.sbean._resolve_bean_lean_dir", return_value=Path("/tmp")), \
                 mock.patch("checkers.bean.sbean.subprocess.run", return_value=fake_proc):
                res = verify_sbean_strict(SAMPLE_SBEAN_BEAN)
            self.assertEqual(res["status"], "failed", msg=bad_stdout)
            self.assertFalse(res["verified"], msg=bad_stdout)

    def test_search_engines_and_experiment_reject_nan_bool_as_int_and_non_bool(self) -> None:
        with self.assertRaises(ValueError):
            EvaluationResult(valid="true", cost=1, descriptor=None, reason="ok", changes_work_metric=False, canonical_key="k")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            EvaluationResult(valid=True, cost=float("nan"), descriptor=None, reason="ok", changes_work_metric=False, canonical_key="k")
        with self.assertRaises(ValueError):
            EvaluationResult(valid=True, cost=float("inf"), descriptor=None, reason="ok", changes_work_metric=False, canonical_key="k")
        with self.assertRaises(ValueError):
            EvaluationResult(valid=True, cost=True, descriptor=None, reason="ok", changes_work_metric=False, canonical_key="k")
        with self.assertRaises(ValueError):
            EvaluationResult(valid=True, cost=1, descriptor=None, reason="ok", changes_work_metric=1, canonical_key="k")  # type: ignore[arg-type]

        task = make_n03_task()
        eng = RandomSearch()
        with self.assertRaises(ValueError):
            eng.run(task, max_proposals=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            eng.run(task, max_seconds=float("nan"))
        with self.assertRaises(ValueError):
            eng.run(task, max_seconds=float("inf"))
        with self.assertRaises(ValueError):
            eng.run(task, max_seconds=True)
        with self.assertRaises(ValueError):
            eng.run(task, shortlist_cap=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            eng.run(task, seed=True)  # type: ignore[arg-type]

        with self.assertRaises(ValueError):
            SearchTask(
                task_id="bad",
                spec_version=True,  # type: ignore[arg-type]
                search_mode="algorithm",
                changes_work_metric_allowed=True,
                metric_name="m",
                baseline_plan=0,
                evaluator=task.evaluator,
                sampler=task.sampler,
                mutator=task.mutator,
            )
        with self.assertRaises(ValueError):
            run_experiment(task, seeds=(True,))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_experiment(task, max_seconds=float("nan"))
        with self.assertRaises(ValueError):
            run_experiment(task, max_proposals=True)  # type: ignore[arg-type]

        # PT-EMC adapter must NOT treat truthy non-bool "true" as available!
        with mock.patch(
            "search.engines.probe_cubeans_availability",
            return_value={
                "pt_emc_available": "true",
                "pinned_cubeans_commit": "1e50b009b4e177789c77592bb48b115f80156b9e",
                "fallback_reason": "test",
            },
        ):
            adapter = CuBeansPTEMCAdapter()
        self.assertFalse(adapter.pt_emc_available)
        self.assertEqual(adapter.actual_engine, "cpu_local_fallback")


if __name__ == "__main__":
    unittest.main()
