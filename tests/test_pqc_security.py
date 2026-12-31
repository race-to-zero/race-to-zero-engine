# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Mandatory post-quantum security regression tests (real OpenSSL >= 3.5 ML-DSA-65)."""

from __future__ import annotations

import base64
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from transparency import pqc_backfill, pqc_policy as pq, signing


def _spki_sha256(pub_pem: str) -> str:
    return pq._pem_spki_sha256(pub_pem)


@unittest.skipUnless(signing.supports_ml_dsa_65(), "OpenSSL >= 3.5 with ML-DSA-65 required")
class TestPostQuantumSecurityPolicy(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._td = tempfile.TemporaryDirectory(prefix="rtz_pqc_test_")
        d = Path(cls._td.name)
        cls.root_priv, cls.root_pub = signing.generate_ml_dsa_65_keypair(d / "root", "root-mldsa65-v1")
        cls.del_priv, cls.del_pub = signing.generate_ml_dsa_65_keypair(d / "del", "dist-mldsa65-v1")
        cls.ed_priv, cls.ed_pub = signing.generate_ed25519_keypair(d / "ed", "dist-ed25519-v1")
        cls.rogue_priv, cls.rogue_pub = signing.generate_ml_dsa_65_keypair(d / "rogue", "rogue-mldsa65-v1")
        cls.root_fp = _spki_sha256(cls.root_pub.read_text())

        now = datetime(2026, 12, 31, 16, 0, 0, tzinfo=timezone.utc)
        cls.now = now
        cls.keyring_body = {
            "schema_version": "rtz-pq-root-keyring-v1",
            "version": 1,
            "root_key": {
                "key_id": "root-mldsa65-v1",
                "algorithm": "ML-DSA-65",
                "public_key_pem": cls.root_pub.read_text(),
            },
            "delegated_keys": [
                {
                    "key_id": "dist-mldsa65-v1",
                    "algorithm": "ML-DSA-65",
                    "status": "active",
                    "scopes": ["distribution_signer"],
                    "expires_utc": (now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "public_key_pem": cls.del_pub.read_text(),
                },
                {
                    "key_id": "dist-ed25519-v1",
                    "algorithm": "Ed25519",
                    "status": "active",
                    "scopes": ["distribution_signer"],
                    "expires_utc": (now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "public_key_pem": cls.ed_pub.read_text(),
                },
                {
                    "key_id": "dist-expired",
                    "algorithm": "ML-DSA-65",
                    "status": "active",
                    "scopes": ["distribution_signer"],
                    "expires_utc": (now - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "public_key_pem": cls.del_pub.read_text(),
                },
                {
                    "key_id": "dist-revoked",
                    "algorithm": "ML-DSA-65",
                    "status": "revoked",
                    "scopes": ["distribution_signer"],
                    "expires_utc": (now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "public_key_pem": cls.del_pub.read_text(),
                },
            ],
        }
        sig = pq.sign_pq_object(
            pq._KEYRING_DOMAIN,
            cls.keyring_body,
            key_id="root-mldsa65-v1",
            private_key_path=cls.root_priv,
            algorithm="ML-DSA-65",
        )
        cls.keyring_doc = {**cls.keyring_body, "root_signature": sig}

    @classmethod
    def tearDownClass(cls) -> None:
        cls._td.cleanup()

    def _keys(self) -> dict:
        return pq.verify_delegated_keyring(self.keyring_doc, pinned_root_spki_sha256=self.root_fp, now=self.now)

    def test_valid_pure_mldsa_and_hybrid_distribution_manifests(self) -> None:
        keys = self._keys()
        arts = {
            "agent.txt": ("agent_instructions", b"Read https://racetozero.dev/\n"),
            "challenges/ML118/v1/cases.json": ("challenge_contracts", b'{"cases":[]}\n'),
        }
        raw = {k: v[1] for k, v in arts.items()}
        m_pq = pq.build_signed_distribution_manifest(
            manifest_version=2,
            artifacts=arts,
            key_id="dist-mldsa65-v1",
            private_key_path=self.del_priv,
            algorithm="ML-DSA-65",
            issued_utc="2026-12-31T16:00:00Z",
        )
        res = pq.verify_distribution_manifest(m_pq, artifact_bytes_by_path=raw, keys_by_id=keys, min_version=2, now=self.now)
        self.assertTrue(res["ok"])
        self.assertEqual(res["algorithm"], "ML-DSA-65")

        # Hybrid signature verifies when BOTH legs are valid.
        body = {k: v for k, v in m_pq.items() if k != "signature"}
        hsig = pq.sign_pq_object(
            pq._DIST_DOMAIN,
            body,
            key_id="dist-mldsa65-v1",
            private_key_path=self.del_priv,
            algorithm="hybrid-ed25519-ml-dsa-65",
            ed25519_key_id="dist-ed25519-v1",
            ed25519_private_key_path=self.ed_priv,
        )
        m_hyb = {**body, "signature": hsig}
        res_h = pq.verify_distribution_manifest(m_hyb, artifact_bytes_by_path=raw, keys_by_id=keys, min_version=2, now=self.now)
        self.assertTrue(res_h["ok"])

        # Corrupting ML-DSA-65 leg MUST fail closed.
        bad_hyb = json.loads(json.dumps(m_hyb))
        bad_sig = bytearray(base64.b64decode(bad_hyb["signature"]["legs"][1]["signature_b64"]))
        bad_sig[0] ^= 0xFF
        bad_hyb["signature"]["legs"][1]["signature_b64"] = base64.b64encode(bytes(bad_sig)).decode()
        with self.assertRaises(pq.PQPolicyError) as ctx:
            pq.verify_distribution_manifest(bad_hyb, artifact_bytes_by_path=raw, keys_by_id=keys, min_version=2, now=self.now)
        self.assertEqual(ctx.exception.code, "INVALID_PQ_SIGNATURE")

    def test_classical_downgrade_unknown_expired_revoked_and_keyring_swap(self) -> None:
        with self.assertRaises(pq.PQPolicyError) as ctx:
            pq.require_pq_algorithm("Ed25519")
        self.assertEqual(ctx.exception.code, "CLASSICAL_DOWNGRADE_REJECTED")

        # Unauthorised keyring replacement (wrong pinned root SPKI fingerprint).
        with self.assertRaises(pq.PQPolicyError) as ctx2:
            pq.verify_delegated_keyring(self.keyring_doc, pinned_root_spki_sha256="0" * 64, now=self.now)
        self.assertEqual(ctx2.exception.code, "ROOT_FINGERPRINT_MISMATCH")

        keys = self._keys()
        for bad_kid, exp_code in [("unknown-k", "KEY_UNKNOWN"), ("dist-expired", "KEY_EXPIRED"), ("dist-revoked", "KEY_REVOKED")]:
            m = {
                "schema_version": pq.DIST_MANIFEST_SCHEMA,
                "manifest_version": 1,
                "issued_utc": "2026-12-31T16:00:00Z",
                "expands_operator_permissions": False,
                "artifacts": {"agent.txt": {"artifact_class": "agent_instructions", "sha256": "0" * 64, "bytes": 0}},
                "signature": {"algorithm": "ML-DSA-65", "key_id": bad_kid, "signature_b64": "AAAA"},
            }
            with self.assertRaises(pq.PQPolicyError) as c:
                pq.verify_distribution_manifest(m, artifact_bytes_by_path={"agent.txt": b""}, keys_by_id=keys, now=self.now)
            self.assertEqual(c.exception.code, exp_code)

    def test_tampered_agent_txt_contract_rollback_and_unavailable_pqc(self) -> None:
        keys = self._keys()
        arts = {"agent.txt": ("agent_instructions", b"orig\n"), "checker.py": ("checker_release", b"print(1)\n")}
        m = pq.build_signed_distribution_manifest(
            manifest_version=5,
            artifacts=arts,
            key_id="dist-mldsa65-v1",
            private_key_path=self.del_priv,
            algorithm="ML-DSA-65",
            issued_utc="2026-12-31T16:00:00Z",
        )
        # Modified agent.txt / checker binary detected.
        with self.assertRaises(pq.PQPolicyError) as c1:
            pq.verify_distribution_manifest(m, artifact_bytes_by_path={"agent.txt": b"evil\n", "checker.py": b"print(1)\n"}, keys_by_id=keys, now=self.now)
        self.assertEqual(c1.exception.code, "ARTIFACT_MODIFIED")

        # Stale / replayed manifest version rollback detected.
        with self.assertRaises(pq.PQPolicyError) as c2:
            pq.verify_distribution_manifest(m, artifact_bytes_by_path={"agent.txt": b"orig\n", "checker.py": b"print(1)\n"}, keys_by_id=keys, min_version=6, now=self.now)
        self.assertEqual(c2.exception.code, "ROLLBACK_DETECTED")

        # Unavailable PQC dependency fails closed.
        with mock.patch.object(pq, "supports_ml_dsa_65", return_value=False):
            with self.assertRaises(pq.PQPolicyError) as c3:
                pq.require_pq_algorithm("ML-DSA-65")
            self.assertEqual(c3.exception.code, "PQC_UNAVAILABLE")

    def test_backfill_provenance_corruption_and_conflicting_checkpoint(self) -> None:
        lines = [
            json.dumps({"event_id": "E1", "type": "plan_evaluated", "receipt_signature_algorithm": "hybrid-ed25519-ml-dsa-65"}),
            json.dumps({"event_id": "R1", "type": "race_registered"}),
        ]
        bf1 = pqc_backfill.build_ledger_backfill(lines)
        self.assertEqual(bf1["tree_size"], 2)
        self.assertFalse(bf1["fabricates_historical_signatures"])
        self.assertEqual(bf1["provenance_breakdown"]["original_hybrid_receipt"], 1)
        self.assertEqual(bf1["provenance_breakdown"]["non_receipt_historical_event"], 1)

        # Prefix consistency check passes when extended append-only.
        lines2 = lines + [json.dumps({"event_id": "E2", "type": "plan_evaluated", "receipt_signature_algorithm": "hybrid-ed25519-ml-dsa-65"})]
        bf2 = pqc_backfill.build_ledger_backfill(lines2, previous_root=bf1["merkle_root_sha256"], previous_tree_size=2)
        self.assertTrue(bf2["prefix_consistency_verified"])

        # Conflicting history (split view) rejected.
        bad_lines = [json.dumps({"event_id": "E1-ALT", "type": "plan_evaluated"})] + lines2[1:]
        with self.assertRaisesRegex(pqc_backfill.BackfillError, "Conflicting history"):
            pqc_backfill.build_ledger_backfill(bad_lines, previous_root=bf1["merkle_root_sha256"], previous_tree_size=2)

        # Corrupted historical record rejected.
        with self.assertRaisesRegex(pqc_backfill.BackfillError, "Corrupted JSON"):
            pqc_backfill.build_ledger_backfill(["{not json"])


if __name__ == "__main__":
    unittest.main()
