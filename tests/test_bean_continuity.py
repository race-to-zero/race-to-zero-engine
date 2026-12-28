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
    canonical_sbean_sha256,
    verify_sbean_strict,
)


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


if __name__ == "__main__":
    unittest.main()
