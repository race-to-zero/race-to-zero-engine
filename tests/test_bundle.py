# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for portable offline verification bundles (`rtz-verification-bundle-v1`)."""

from __future__ import annotations

import copy
import json
import pathlib
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from unittest import mock

from security import sandbox  # noqa: E402
from transparency import bundle as bundle_mod  # noqa: E402
from transparency import signing  # noqa: E402

CORPUS_DIR = REPO_ROOT / "challenges" / "corpus" / "sbean"
M03_48_PATH = CORPUS_DIR / "m03_candidate_48ops.sbean"
M03_WRONG_PATH = CORPUS_DIR / "m03_wrong_math_valid_sbean.sbean"
A01_COPY_PATH = CORPUS_DIR / "a01_parser_fixture_copy.sbean"


def _make_ephemeral_signer(td: pathlib.Path) -> tuple[dict, dict]:
    ed_priv, ed_pub = signing.generate_ed25519_keypair(td, "bnd-ed-1")
    keys = [{
        "key_id": "bnd-ed-1",
        "algorithm": signing.ALG_ED25519,
        "roles": ["verifier"],
        "public_key_pem": ed_pub.read_text(encoding="utf-8"),
        "status": "active",
        "revoked_at_utc": None,
    }]
    signer: dict = {
        "algorithm": signing.ALG_ED25519,
        "private_key_path": ed_priv,
        "key_id": "bnd-ed-1",
    }
    if signing.supports_ml_dsa_65():
        pq_priv, pq_pub = signing.generate_ml_dsa_65_keypair(td, "bnd-pq-1")
        keys.append({
            "key_id": "bnd-pq-1",
            "algorithm": signing.ALG_ML_DSA_65,
            "roles": ["verifier"],
            "public_key_pem": pq_pub.read_text(encoding="utf-8"),
            "status": "active",
            "revoked_at_utc": None,
        })
        signer.update({
            "algorithm": signing.ALG_HYBRID,
            "pq_private_key_path": pq_priv,
            "pq_key_id": "bnd-pq-1",
        })
    keyring = {
        "schema_version": signing.KEYRING_SCHEMA_VERSION,
        "status": "test_ephemeral",
        "keys": keys,
    }
    return signer, keyring


def _assert_no_collapsed_verified_key(obj, tc: unittest.TestCase) -> None:
    if isinstance(obj, dict):
        tc.assertNotIn("verified", obj, msg=f"Collapsed 'verified' key found: {obj.keys()}")
        for v in obj.values():
            _assert_no_collapsed_verified_key(v, tc)
    elif isinstance(obj, list):
        for item in obj:
            _assert_no_collapsed_verified_key(item, tc)


class TestVerificationBundle(unittest.TestCase):
    """End-to-end build, tamper detection, and offline replay tests."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_bundle_")
        self.td = pathlib.Path(self.tmp.name)
        self.signer, self.keyring = _make_ephemeral_signer(self.td)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_m03_48_bundle_build_sign_and_offline_verify(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-48",
            parent_id="RTZ-DEMO-M03-80",
            incumbent_cost=80,
            replay_lean=True,
            attestations=[{"kind": "local_replay", "reference": "lean4.14.0"}],
            signer=self.signer,
        )
        _assert_no_collapsed_verified_key(bnd, self)
        self.assertEqual(bnd["schema_version"], bundle_mod.BUNDLE_SCHEMA_VERSION)
        self.assertEqual(bnd["derived_cost"]["value"], 48)
        self.assertEqual(bnd["derived_cost"]["savings_pct"], 40.0)
        self.assertTrue(bnd["derived_cost"]["strict_reduction"])
        self.assertEqual(len(bnd["signatures"]), 1)
        if signing.supports_ml_dsa_65():
            self.assertEqual(bnd["signatures"][0]["algorithm"], signing.ALG_HYBRID)

        # Write to file and verify via verify_bundle_file (strict bounded JSON loader).
        bnd_path = self.td / "m03_48.bundle.json"
        bnd_path.write_text(json.dumps(bnd, indent=2), encoding="utf-8")

        res = bundle_mod.verify_bundle_file(bnd_path, replay_lean=True, keyring=self.keyring)
        _assert_no_collapsed_verified_key(res, self)
        self.assertEqual(res["status"], "passed", res)
        self.assertFalse(res["tampered_or_disagreement"])
        self.assertEqual(res["discrepancies"], [])
        self.assertTrue(res["bundle_sha256_valid"])
        self.assertTrue(res["submission_sha256_valid"])
        self.assertTrue(res["spec_sha256_valid"])
        self.assertEqual(res["provenance_status"], "verified")
        self.assertTrue(res["eligible_for_record"])
        self.assertEqual(res["dimensions"]["mathematical_correctness"]["status"], "proved")
        self.assertEqual(res["dimensions"]["empirical_performance"]["status"], "pending")
        self.assertEqual(res["dimensions"]["independent_reproduction"]["status"], "pending")

    def test_tampered_submission_bytes_rejected(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-48",
            incumbent_cost=80,
            replay_lean=True,
        )
        tampered = copy.deepcopy(bnd)
        tampered["canonical_submission"]["content_utf8"] += "\n// tampered\n"
        res = bundle_mod.verify_bundle_offline(tampered, replay_lean=True)
        self.assertEqual(res["status"], "failed")
        self.assertTrue(res["tampered_or_disagreement"])
        self.assertFalse(res["submission_sha256_valid"])
        self.assertFalse(res["bundle_sha256_valid"])
        self.assertFalse(res["eligible_for_record"])

    def test_tampered_derived_cost_caught_even_if_bundle_sha_recomputed(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-48",
            incumbent_cost=80,
            replay_lean=True,
        )
        forged = copy.deepcopy(bnd)
        forged["derived_cost"]["value"] = 12
        forged["bundle_sha256"] = bundle_mod._compute_bundle_sha256(forged)
        res = bundle_mod.verify_bundle_offline(forged, replay_lean=True)
        self.assertEqual(res["status"], "failed")
        self.assertTrue(res["tampered_or_disagreement"])
        self.assertTrue(res["bundle_sha256_valid"])
        self.assertTrue(any("derived_cost.value mismatch" in d for d in res["discrepancies"]), res["discrepancies"])
        self.assertEqual(res["derived_cost"]["value"], 48)
        self.assertFalse(res["eligible_for_record"])

    def test_wrong_math_bundle_claiming_proved_caught_by_lean_replay(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_WRONG_PATH,
            discovery_id="RTZ-DEMO-M03-BAD",
            incumbent_cost=80,
            replay_lean=True,
        )
        forged = copy.deepcopy(bnd)
        forged["formal_proof_evidence"]["status"] = "proved"
        forged["verification_dimensions"]["mathematical_correctness"]["status"] = "proved"
        forged["derived_cost"]["value"] = 48
        forged["bundle_sha256"] = bundle_mod._compute_bundle_sha256(forged)

        res = bundle_mod.verify_bundle_offline(forged, replay_lean=True)
        self.assertEqual(res["status"], "failed")
        self.assertTrue(res["tampered_or_disagreement"])
        self.assertEqual(res["dimensions"]["mathematical_correctness"]["status"], "failed")
        self.assertTrue(any("mathematical_correctness" in d for d in res["discrepancies"]), res["discrepancies"])
        self.assertFalse(res["eligible_for_record"])

    def test_tampered_spec_sha256_caught(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-48",
            incumbent_cost=80,
            replay_lean=True,
        )
        forged = copy.deepcopy(bnd)
        forged["race_specification"]["spec_sha256"] = "0" * 64
        forged["bundle_sha256"] = bundle_mod._compute_bundle_sha256(forged)
        res = bundle_mod.verify_bundle_offline(forged, replay_lean=True)
        self.assertEqual(res["status"], "failed")
        self.assertTrue(res["tampered_or_disagreement"])
        self.assertFalse(res["spec_sha256_valid"])
        self.assertTrue(any("spec_sha256 mismatch" in d for d in res["discrepancies"]), res["discrepancies"])

    def test_executable_and_unknown_fields_rejected_by_schema(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-48",
            incumbent_cost=80,
            replay_lean=False,
        )
        for extra_key in ("proof_script", "shell", "verified"):
            bad = copy.deepcopy(bnd)
            bad[extra_key] = True if extra_key == "verified" else "echo pwned"
            res = bundle_mod.verify_bundle_offline(bad, replay_lean=False)
            self.assertEqual(res["status"], "failed")
            self.assertTrue(res["tampered_or_disagreement"])
            self.assertTrue(any(extra_key in d for d in res["discrepancies"]), res["discrepancies"])

    def test_a01_copy_fixture_bundle_cannot_claim_math_correctness(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            A01_COPY_PATH,
            discovery_id="RTZ-DEMO-A01-COPY",
            replay_lean=True,
        )
        forged = copy.deepcopy(bnd)
        forged["formal_proof_evidence"]["status"] = "proved"
        forged["verification_dimensions"]["mathematical_correctness"]["status"] = "proved"
        forged["verification_dimensions"]["gradient_correctness"]["status"] = "proved"
        forged["bundle_sha256"] = bundle_mod._compute_bundle_sha256(forged)

        res = bundle_mod.verify_bundle_offline(forged, replay_lean=True)
        self.assertEqual(res["status"], "failed")
        self.assertTrue(res["tampered_or_disagreement"])
        self.assertEqual(res["dimensions"]["mathematical_correctness"]["status"], "failed")
        self.assertEqual(res["dimensions"]["gradient_correctness"]["status"], "failed")
        self.assertFalse(res["eligible_for_record"])

    def test_signature_cannot_substitute_for_math_proof(self) -> None:
        # Even a legitimately signed bundle containing wrong math MUST fail!
        bnd = bundle_mod.build_verification_bundle(
            M03_WRONG_PATH,
            discovery_id="RTZ-DEMO-M03-SIGNED-BAD",
            incumbent_cost=80,
            replay_lean=True,
            signer=self.signer,
        )
        res = bundle_mod.verify_bundle_offline(bnd, replay_lean=True, keyring=self.keyring)
        self.assertEqual(res["provenance_status"], "verified")
        self.assertEqual(res["status"], "failed")
        self.assertEqual(res["dimensions"]["mathematical_correctness"]["status"], "failed")
        self.assertFalse(res["eligible_for_record"])

    def test_verify_bundle_with_production_isolation_policy(self) -> None:
        bnd = bundle_mod.build_verification_bundle(
            M03_48_PATH,
            discovery_id="RTZ-DEMO-M03-ISO",
            incumbent_cost=80,
            replay_lean=False,
        )
        pol = sandbox.production_isolation_policy()
        no_cg = {
            "bwrap": True, "bwrap_path": "/usr/bin/bwrap", "unshare": True, "unshare_path": "/usr/bin/unshare",
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": True, "hard_fs_isolation": True, "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_cg):
            r_unavail = bundle_mod.verify_bundle_offline(bnd, replay_lean=True, isolation_policy=pol)
        self.assertEqual(r_unavail["status"], "failed")
        self.assertEqual(r_unavail["isolation_receipt"]["sandbox_status"], "unavailable")

        caps = sandbox.probe_sandbox_capabilities()
        if not (caps["hard_fs_isolation"] and caps["hard_network_isolation"] and caps["hard_cgroup_limits"]):
            self.skipTest(sandbox.SKIPPED_LIVE_TEST_NOTE)
        r_live = bundle_mod.verify_bundle_offline(bnd, replay_lean=True, isolation_policy=pol)
        self.assertEqual(r_live["isolation_receipt"]["sandbox_status"], "enforced")
        self.assertTrue(r_live["isolation_receipt"]["enforced_isolation"]["network_namespace"])
        self.assertTrue(r_live["isolation_receipt"]["enforced_isolation"]["systemd_run_cgroup_v2"])
        self.assertEqual(r_live["derived_cost"]["value"], 48)
        self.assertEqual(r_live["dimensions"]["mathematical_correctness"]["status"], "proved")


if __name__ == "__main__":
    unittest.main()
