# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for `tools.operator_config` (`rtz-operator-config-v1`)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import operator_config as oc


class TestOperatorConfig(unittest.TestCase):
    def test_safe_defaults(self) -> None:
        cfg = oc.default_operator_config()
        self.assertEqual(cfg.schema_version, "rtz-operator-config-v1")
        self.assertFalse(cfg.allow_gpu)
        self.assertEqual(cfg.gpu_devices, ())
        self.assertFalse(cfg.allow_pr_submit)
        self.assertFalse(cfg.allow_cross_device_opt_in)
        self.assertEqual(cfg.max_concurrent_tasks, 1)
        self.assertFalse(cfg.allow_paid_backends)
        self.assertEqual(cfg.max_spend_usd, 0.0)
        self.assertEqual(cfg.hardware_profile, "cpu-only")
        self.assertEqual(cfg.allowed_tracks, ("algorithm",))
        self.assertTrue(cfg.stop_conditions.stop_on_contract_change)
        self.assertTrue(cfg.stop_conditions.stop_on_revocation)
        self.assertTrue(cfg.stop_conditions.stop_on_budget_exhausted)

    def test_gpu_and_pr_submit_require_explicit_opt_in(self) -> None:
        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(gpu_devices=["cuda:0"])
        gpu_cfg = oc.default_operator_config(allow_gpu=True, gpu_devices=["cuda:0"])
        self.assertEqual(gpu_cfg.hardware_profile, "gpu")
        self.assertEqual(gpu_cfg.gpu_devices, ("cuda:0",))

        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(allow_pr_submit=True)
        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(allow_pr_submit=True, operator_github_login="alice")
        pr_cfg = oc.default_operator_config(
            allow_pr_submit=True,
            operator_github_login="alice",
            operator_owner_id=123456,
        )
        self.assertTrue(pr_cfg.allow_pr_submit)
        self.assertEqual(pr_cfg.operator_owner_id, 123456)

    def test_max_concurrent_tasks_and_cross_device_opt_in(self) -> None:
        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(max_concurrent_tasks=2)
        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(allow_cross_device_opt_in=True, max_concurrent_tasks=31)
        with self.assertRaises(oc.OperatorConfigError):
            oc.default_operator_config(max_concurrent_tasks=True)  # type: ignore[arg-type]
        opt_in = oc.default_operator_config(allow_cross_device_opt_in=True, max_concurrent_tasks=30)
        self.assertEqual(opt_in.max_concurrent_tasks, 30)

    def test_never_silently_expands_limits(self) -> None:
        base = oc.default_operator_config(
            cpu_limit=4,
            memory_limit_mb=4096,
            wall_clock_budget_seconds=1800,
            evaluation_budget=500,
            allow_gpu=False,
            allow_pr_submit=False,
        )
        tighter = oc.narrow_operator_config(
            base,
            {"cpu_limit": 2, "memory_limit_mb": 2048, "wall_clock_budget_seconds": 600, "evaluation_budget": 100},
        )
        self.assertEqual(tighter.cpu_limit, 2)
        self.assertEqual(tighter.evaluation_budget, 100)

        for bad_override in (
            {"cpu_limit": 8},
            {"memory_limit_mb": 8192},
            {"wall_clock_budget_seconds": 3600},
            {"evaluation_budget": 1000},
            {"allow_gpu": True},
            {"allow_pr_submit": True},
            {"allow_paid_backends": True},
            {"allowed_tracks": ["algorithm", "optimiser"]},
            {"stop_conditions": {"stop_on_revocation": False}},
            {"stop_conditions": {"max_consecutive_failures": 50}},
        ):
            with self.assertRaises(oc.OperatorConfigError, msg=f"Should reject {bad_override}"):
                oc.narrow_operator_config(base, bad_override)

    def test_strict_json_loader_and_worker_policy_conversion(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_opcfg_") as td:
            dup = Path(td) / "dup.json"
            dup.write_text('{"schema_version":"rtz-operator-config-v1","cpu_limit":1,"cpu_limit":2}', encoding="utf-8")
            with self.assertRaises(oc.OperatorConfigError):
                oc.load_operator_config(dup)

            unk = Path(td) / "unk.json"
            unk.write_text(json.dumps({"schema_version": "rtz-operator-config-v1", "shell_cmd": "id"}), encoding="utf-8")
            with self.assertRaises(oc.OperatorConfigError):
                oc.load_operator_config(unk)

            tpl = Path(td) / "template.json"
            tpl.write_text(oc.render_default_template(), encoding="utf-8")
            loaded = oc.load_operator_config(tpl)
            pol = loaded.to_worker_policy()
            self.assertEqual(pol.cpu_limit, loaded.cpu_limit)
            self.assertEqual(pol.hardware_profile, "cpu-only")
            self.assertEqual(pol.max_spend_usd, 0.0)


if __name__ == "__main__":
    unittest.main()
