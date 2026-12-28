# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for authoritative CPU-first capabilities config and runtime invariants."""

from __future__ import annotations

import copy
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest

from bench.controller import (
    BenchmarkController,
    ControllerConfig,
    DispatchDisabledError,
    IsolationStatus,
    OperatorApproval,
)
from bench.federation import OperatorRegistry
from optimisers.meta_evolve import (
    assert_production_promotion_disabled,
    promote_optimiser_to_production,
)
from security.capabilities import (
    CAPABILITY_STATUSES,
    EXPECTED_PUBLIC_NOTICES,
    REQUIRED_CAPABILITIES,
    CapabilityDisabledError,
    assert_capability_enabled,
    assert_runtime_matches_capabilities,
    compact_capabilities_summary,
    get_capability,
    load_capabilities,
    main as capabilities_main,
    validate_capabilities_doc,
)
from transparency.cli import build_parser, main as rtz_main
from worker.session import run_benchmark_session

REPO_ROOT = Path(__file__).resolve().parent.parent


def _valid_approval() -> OperatorApproval:
    return OperatorApproval(
        approved=True,
        operator_id="op-test",
        approval_token_id="tok-1",
        approval_token_sha256="a" * 64,
        issued_utc="2026-12-28T00:00:00Z",
        expires_utc="2026-12-29T00:00:00Z",
        scope_note="test-only",
    )


def _valid_iso() -> IsolationStatus:
    return IsolationStatus(
        dedicated_host=True,
        network_disabled=True,
        secrets_absent=True,
        personal_mounts_absent=True,
        host_sockets_absent=True,
        not_public_ci_runner=True,
        arbitrary_shell_disabled=True,
        offline_manifest_verified=True,
    )


class TestCapabilities(unittest.TestCase):
    def test_live_capabilities_schema_statuses_notices_and_invariants(self) -> None:
        cfg = load_capabilities()
        self.assertEqual(validate_capabilities_doc(cfg), [])
        self.assertEqual(cfg["schema_version"], "rtz-capabilities-v1")
        self.assertEqual(cfg["launch_profile"], "cpu_first_lean")
        self.assertEqual(cfg["governance_mode"], "bootstrap_founder_governed")
        self.assertEqual(cfg["target_governance_mode"], "established_decentralised")
        self.assertFalse(cfg["gpu_required"])
        self.assertFalse(cfg["autonomous_production_promotion_allowed"])
        self.assertEqual(
            CAPABILITY_STATUSES,
            (
                "available_locally",
                "available_for_public_contribution",
                "research_only",
                "disabled_by_policy",
                "awaiting_implementation",
                "awaiting_infrastructure",
                "awaiting_explicit_release_authorisation",
            ),
        )
        self.assertEqual(cfg["public_notices"], dict(EXPECTED_PUBLIC_NOTICES))
        self.assertEqual(tuple(cfg["capabilities"].keys()), REQUIRED_CAPABILITIES)
        self.assertEqual(cfg["capabilities"]["static_website_launch"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["cpu_discovery"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["lean_verification"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["cpu_proof_reproduction"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["competitive_submission"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["competitive_scoring"]["status"], "available_for_public_contribution")
        self.assertEqual(cfg["capabilities"]["gpu_benchmarking"]["status"], "disabled_by_policy")
        self.assertFalse(cfg["capabilities"]["gpu_benchmarking"]["available_locally"])
        self.assertEqual(cfg["capabilities"]["optimiser_research"]["status"], "research_only")
        self.assertTrue(cfg["capabilities"]["optimiser_research"]["available_locally"])
        self.assertEqual(cfg["capabilities"]["autonomous_optimiser_promotion"]["status"], "disabled_by_policy")
        self.assertFalse(cfg["capabilities"]["autonomous_optimiser_promotion"]["available_locally"])
        for name in ("gpu_benchmarking", "optimiser_research", "autonomous_optimiser_promotion"):
            self.assertFalse(cfg["capabilities"][name]["enabled_in_production"], name)
        for name in (
            "static_website_launch",
            "cpu_discovery",
            "lean_verification",
            "cpu_proof_reproduction",
            "competitive_submission",
            "competitive_scoring",
        ):
            self.assertTrue(cfg["capabilities"][name]["enabled_in_production"], name)

    def test_fail_closed_on_missing_corrupt_unknown_or_contradictory_docs(self) -> None:
        cfg = load_capabilities()
        with self.assertRaises(CapabilityDisabledError):
            get_capability("nonexistent_cap", doc=cfg)
        with self.assertRaises(CapabilityDisabledError):
            load_capabilities(REPO_ROOT / "security" / "does_not_exist_caps.json")

        with tempfile.TemporaryDirectory() as td:
            bad_json = Path(td) / "corrupt.json"
            bad_json.write_text("{not valid json", encoding="utf-8")
            with self.assertRaises(CapabilityDisabledError):
                load_capabilities(bad_json)

        for mutator in (
            lambda d: d.__setitem__("gpu_required", True),
            lambda d: d.__setitem__("autonomous_production_promotion_allowed", True),
            lambda d: d["capabilities"]["gpu_benchmarking"].__setitem__("enabled_in_production", True),
            lambda d: d["capabilities"]["gpu_benchmarking"].__setitem__("status", "available_locally"),
            lambda d: d["capabilities"]["gpu_benchmarking"].__setitem__("available_locally", True),
            lambda d: d["capabilities"]["autonomous_optimiser_promotion"].__setitem__("enabled_in_production", True),
            lambda d: d["capabilities"]["optimiser_research"].__setitem__("enabled_in_production", True),
            lambda d: d["capabilities"].pop("lean_verification"),
        ):
            bad = copy.deepcopy(cfg)
            mutator(bad)
            with self.assertRaises(CapabilityDisabledError):
                validate_capabilities_doc(bad)

        # Disabled/awaiting capabilities fail closed for production context.
        with self.assertRaises(CapabilityDisabledError):
            assert_capability_enabled("gpu_benchmarking", context="production", doc=cfg)
        with self.assertRaises(CapabilityDisabledError):
            assert_capability_enabled("gpu_benchmarking", context="local", doc=cfg)
        with self.assertRaises(CapabilityDisabledError):
            assert_capability_enabled("autonomous_optimiser_promotion", context="production", doc=cfg)
        # Stage 2 CPU discovery is active under bootstrap_founder_governed.
        self.assertEqual(
            assert_capability_enabled("cpu_discovery", context="local", doc=cfg)["status"],
            "available_for_public_contribution",
        )
        self.assertEqual(
            assert_capability_enabled("cpu_discovery", context="production", doc=cfg)["status"],
            "available_for_public_contribution",
        )

    def test_runtime_consistency_and_cli_check(self) -> None:
        report = assert_runtime_matches_capabilities()
        self.assertTrue(report["ok"])
        self.assertTrue(all(report["checks"].values()))

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = capabilities_main(["--check", "--json"])
        self.assertEqual(rc, 0)
        self.assertTrue(json.loads(buf.getvalue())["ok"])

        # Contradictory approval_policy.json fails closed.
        with tempfile.TemporaryDirectory() as td:
            ap = json.loads((REPO_ROOT / "security" / "approval_policy.json").read_text(encoding="utf-8"))
            ap["operations"]["approved_gpu_benchmarking"]["production_status"] = "disabled_pending_prerequisites"
            ap_path = Path(td) / "ap.json"
            ap_path.write_text(json.dumps(ap), encoding="utf-8")
            with self.assertRaises(CapabilityDisabledError):
                assert_runtime_matches_capabilities(approval_policy_path=ap_path)

            bad_cap = copy.deepcopy(load_capabilities())
            bad_cap["capabilities"]["gpu_benchmarking"]["status"] = "available_locally"
            bad_cap_path = Path(td) / "bad_caps.json"
            bad_cap_path.write_text(json.dumps(bad_cap), encoding="utf-8")
            err_buf = io.StringIO()
            with redirect_stderr(err_buf):
                rc_bad = capabilities_main(["--check", "--path", str(bad_cap_path)])
            self.assertEqual(rc_bad, 1)

    def test_gpu_and_promotion_runtime_guards(self) -> None:
        # 1. bench/controller production guards fail closed even when approval is supplied.
        ctrl_enforced = BenchmarkController(
            ControllerConfig(
                gpu_dispatch_enabled=True,
                approval=_valid_approval(),
                enforce_capability_policy=True,
            )
        )
        with self.assertRaises(DispatchDisabledError):
            ctrl_enforced.assert_dispatch_allowed(now_utc="2026-12-28T12:00:00Z")

        ctrl_default = BenchmarkController(
            ControllerConfig(gpu_dispatch_enabled=True, approval=_valid_approval())
        )
        with self.assertRaises(DispatchDisabledError):
            ctrl_default.assert_production_dispatch_allowed(now_utc="2026-12-28T12:00:00Z")
        with self.assertRaises(DispatchDisabledError):
            ctrl_default.acquire_job_lease(
                job_id="prod-1",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=10.0,
                requested_memory_bytes=1024,
                isolation=_valid_iso(),
                now_utc="2026-12-28T12:00:00Z",
                production=True,
            )

        # 2. bench/federation production operator registration fails closed.
        reg = OperatorRegistry()
        with self.assertRaises(CapabilityDisabledError):
            reg.register_production_operator({})

        # 3. worker/session reports disabled_by_policy + planned notice with zero GPU execution.
        with tempfile.TemporaryDirectory() as td:
            rep = run_benchmark_session(race_id="A01", state_dir=td)
            self.assertEqual(rep["status"], "gpu_dispatch_disabled")
            self.assertEqual(rep["capability_status"], "disabled_by_policy")
            self.assertEqual(rep["notice"], "GPU benchmarking is planned for a future release.")
            self.assertFalse(rep["gpu_executed"])
            self.assertFalse(rep["cuda_invoked"])
            self.assertEqual(rep["spend_usd"], 0.0)

        # 4. optimisers/meta_evolve production promotion guards fail closed.
        assert_production_promotion_disabled()
        bad_doc = copy.deepcopy(load_capabilities())
        bad_doc["capabilities"]["autonomous_optimiser_promotion"]["status"] = "available_locally"
        with self.assertRaises(CapabilityDisabledError):
            assert_production_promotion_disabled(bad_doc)
        with self.assertRaises(CapabilityDisabledError):
            promote_optimiser_to_production("obean_metropolis_v1")

    def test_rtz_cli_capabilities_status_and_help_notices(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = rtz_main(["capabilities", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["launch_profile"], "cpu_first_lean")
        self.assertEqual(len(payload["capabilities"]), 9)
        self.assertEqual(payload["public_notices"], dict(EXPECTED_PUBLIC_NOTICES))

        with tempfile.TemporaryDirectory() as td:
            buf_s = io.StringIO()
            with redirect_stdout(buf_s):
                rc_s = rtz_main(["status", "--state-dir", td, "--json"])
            self.assertEqual(rc_s, 0)
            st = json.loads(buf_s.getvalue())
            self.assertEqual(st["capabilities"], compact_capabilities_summary())
            self.assertEqual(st["capabilities"]["gpu_benchmarking"], "disabled_by_policy")
            self.assertEqual(st["capabilities"]["autonomous_optimiser_promotion"], "disabled_by_policy")

        parser = build_parser()
        help_text = parser.format_help()
        self.assertIn("disabled_by_policy", help_text)
        self.assertIn("research_only", help_text)


if __name__ == "__main__":
    unittest.main()
