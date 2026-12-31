# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the encrypted offline ML-DSA-65 ceremony kit (disposable keys only)."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from transparency import offline_ceremony as oc, pqc_policy as pq, signing


@unittest.skipUnless(signing.supports_ml_dsa_65(), "OpenSSL >= 3.5 with ML-DSA-65 required")
class TestOfflineCeremonyKit(unittest.TestCase):
    def test_full_disposable_lifecycle_rehearsal(self) -> None:
        rep = oc.rehearse_full_lifecycle()
        self.assertTrue(rep["ok"])
        self.assertTrue(rep["rehearsal_only"])
        self.assertFalse(rep["production_root_generated"])
        self.assertTrue(rep["root_encrypted_at_rest"])
        self.assertTrue(rep["dist_manifest_verified"])
        self.assertTrue(rep["checkpoint_verified_with_restored_key"])
        self.assertEqual(rep["checkpoint_tree_size"], 1244)
        self.assertTrue(rep["restored_keyring_verified"])
        self.assertTrue(rep["renewal_warning_triggered_at_day_75"])
        self.assertEqual(len(rep["kit_checksums"]), len(oc.KIT_FILES))

    def test_verify_checksums_and_fail_closed_renewal(self) -> None:
        good = oc.compute_kit_checksums()
        self.assertTrue(oc.verify_kit_checksums(good)["ok"])
        bad = dict(good)
        k0 = next(iter(bad))
        bad[k0] = "0" * 64
        with self.assertRaisesRegex(oc.CeremonyError, "checksum verification failed"):
            oc.verify_kit_checksums(bad)

        # Incomplete manifests (missing any required kit file) and extra entries MUST fail closed!
        incomplete = {k: v for k, v in good.items() if k != k0}
        with self.assertRaisesRegex(oc.CeremonyError, "Incomplete or invalid checksums manifest"):
            oc.verify_kit_checksums(incomplete)
        extra = {**good, "transparency/untracked.py": "0" * 64}
        with self.assertRaisesRegex(oc.CeremonyError, "Incomplete or invalid checksums manifest"):
            oc.verify_kit_checksums(extra)

        # Committed pinned manifest file must pass complete verification!
        pinned_path = Path(oc.REPO_ROOT) / "transparency" / "offline_ceremony_checksums.json"
        if pinned_path.is_file():
            import json as _json
            self.assertTrue(oc.verify_kit_checksums(_json.loads(pinned_path.read_text(encoding="utf-8")))["complete_kit"])

        # Empty or incompatible keyrings must NEVER silently report renewal unnecessary!
        for empty_doc in ({}, {"delegated_keys": []}, {"keys": []}):
            with self.assertRaisesRegex(oc.CeremonyError, "Incompatible or empty keyring"):
                oc.check_delegation_renewal(empty_doc)

        # Production rtz-keyring-v1 (`keys` field) works properly and flags missing expiry.
        prod_kr = {
            "schema_version": "rtz-keyring-v1",
            "keys": [{"key_id": "prod-k1", "algorithm": "ML-DSA-65", "status": "active", "roles": ["verifier"]}],
        }
        res = oc.check_delegation_renewal(prod_kr, warn_days=30)
        self.assertTrue(res["needs_renewal"])
        self.assertEqual(res["keyring_field"], "keys")
        self.assertEqual(res["alerts"][0]["status"], "missing_expiry")

    def test_wrong_passphrase_fails_restore(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            src = base / "src"
            src.mkdir()
            (src / "secret.txt").write_text("dummy", encoding="utf-8")
            p1 = base / "p1.txt"
            p2 = base / "p2.txt"
            p1.write_text("a" * 32, encoding="utf-8")
            p2.write_text("b" * 32, encoding="utf-8")
            bkp = oc.create_encrypted_backup(src, base / "bkp.enc", p1)
            self.assertGreater(bkp["bytes"], 0)
            with self.assertRaisesRegex(oc.CeremonyError, "decryption failed"):
                oc.restore_encrypted_backup(base / "bkp.enc", base / "out", p2)

    def test_documented_cli_end_to_end_lifecycle(self) -> None:
        """Execute every CLI command documented in POST_QUANTUM_READINESS.md §4 with disposable keys."""
        def _cli(*args: str, expect_ok: bool = True) -> dict:
            r = subprocess.run(
                [sys.executable, "-m", "transparency.offline_ceremony", *args],
                capture_output=True,
                text=True,
                check=False,
            )
            if expect_ok:
                self.assertEqual(r.returncode, 0, f"CLI failed {args}: stderr={r.stderr}\nstdout={r.stdout}")
                return json.loads(r.stdout) if r.stdout.strip() else {}
            self.assertNotEqual(r.returncode, 0, f"CLI unexpectedly succeeded {args}: stdout={r.stdout}")
            return {}

        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pass_f = base / "pass.txt"
            pass_f.write_bytes(os.urandom(24).hex().encode("ascii"))
            os.chmod(pass_f, 0o600)
            custody = base / "custody"
            artifacts = base / "artifacts"
            artifacts.mkdir()
            (artifacts / "agent.txt").write_bytes(b"cli-test-agent\n")

            # 1. checksums & verify-checksums (+ tamper failure)
            cs = _cli("checksums")
            cs_f = base / "kit_checksums.json"
            cs_f.write_text(json.dumps(cs, indent=2), encoding="utf-8")
            self.assertTrue(_cli("verify-checksums", "--expected", str(cs_f))["ok"])
            bad_cs_f = base / "bad_checksums.json"
            bad_cs = dict(cs)
            bad_cs[next(iter(bad_cs))] = "f" * 64
            bad_cs_f.write_text(json.dumps(bad_cs), encoding="utf-8")
            _cli("verify-checksums", "--expected", str(bad_cs_f), expect_ok=False)

            # 2. generate-root (root + delegated v1 + replacement delegated v2)
            root = _cli("generate-root", "--out-dir", str(custody), "--key-id", "rtz-root-cli", "--pass-file", str(pass_f))
            del1 = _cli("generate-root", "--out-dir", str(custody), "--key-id", "rtz-del-v1", "--pass-file", str(pass_f))
            del2 = _cli("generate-root", "--out-dir", str(custody), "--key-id", "rtz-del-v2", "--pass-file", str(pass_f))
            fp = root["spki_sha256"]

            # 3. sign-keyring & verify-keyring (--pinned-root-fp)
            now = datetime.now(timezone.utc)
            kr_body = {
                "schema_version": "rtz-pq-root-keyring-v1",
                "version": 1,
                "rehearsal_only": True,
                "root_key": {
                    "key_id": root["key_id"],
                    "algorithm": signing.ALG_ML_DSA_65,
                    "public_key_pem": Path(root["pub_path"]).read_text(encoding="utf-8"),
                },
                "delegated_keys": [
                    {
                        "key_id": del1["key_id"],
                        "algorithm": signing.ALG_ML_DSA_65,
                        "status": "active",
                        "scopes": ["distribution_signer", "checkpoint_signer"],
                        "expires_utc": (now + timedelta(days=10)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "public_key_pem": Path(del1["pub_path"]).read_text(encoding="utf-8"),
                    }
                ],
            }
            kr_in = base / "draft_kr.json"
            kr_out = custody / "signed_keyring.json"
            kr_in.write_text(json.dumps(kr_body, indent=2), encoding="utf-8")
            _cli(
                "sign-keyring", "--in", str(kr_in), "--out", str(kr_out),
                "--root-key-id", root["key_id"], "--root-priv-enc", root["priv_enc_path"],
                "--pass-file", str(pass_f),
            )
            vk = _cli("verify-keyring", "--keyring", str(kr_out), "--pinned-root-fp", fp)
            self.assertEqual(vk["delegated_key_ids"], ["rtz-del-v1"])

            # 4. renewal-check flags expiring v1 & produces draft
            rc = _cli("renewal-check", "--keyring", str(kr_out), "--warn-days", "30")
            self.assertTrue(rc["needs_renewal"])
            self.assertEqual(rc["alerts"][0]["status"], "expiring_soon")
            self.assertIsNotNone(rc["unsigned_renewal_draft"])

            # 5. sign-checkpoint & verify-checkpoint (+ rollback failure)
            cp_in = base / "cp.json"
            cp_out = base / "signed_cp.json"
            cp_in.write_text(json.dumps({
                "schema_version": "rtz-pq-checkpoint-v1",
                "tree_size": 1244,
                "merkle_root_sha256": "73df0e7b2a7fd939eb191cb8b46e9d12879b443547a8cab86d4f28a5f6ae9b3e",
                "issued_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
            }), encoding="utf-8")
            _cli(
                "sign-checkpoint", "--in", str(cp_in), "--out", str(cp_out),
                "--key-id", del1["key_id"], "--priv-enc", del1["priv_enc_path"], "--pass-file", str(pass_f),
            )
            self.assertTrue(_cli(
                "verify-checkpoint", "--checkpoint", str(cp_out), "--keyring", str(kr_out),
                "--pinned-root-fp", fp, "--min-tree-size", "1244",
            )["ok"])
            _cli(
                "verify-checkpoint", "--checkpoint", str(cp_out), "--keyring", str(kr_out),
                "--pinned-root-fp", fp, "--min-tree-size", "1245", expect_ok=False,
            )

            # 6. sign-manifest & verify-manifest (--artifacts-root + tamper failure)
            raw_agent = (artifacts / "agent.txt").read_bytes()
            man_in = base / "man.json"
            man_out = base / "signed_man.json"
            man_in.write_text(json.dumps({
                "schema_version": pq.DIST_MANIFEST_SCHEMA,
                "manifest_version": 1,
                "issued_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "expands_operator_permissions": False,
                "artifacts": {
                    "agent.txt": {
                        "artifact_class": "agent_instructions",
                        "sha256": oc.sha256_bytes(raw_agent),
                        "bytes": len(raw_agent),
                    }
                },
            }), encoding="utf-8")
            _cli(
                "sign-manifest", "--in", str(man_in), "--out", str(man_out),
                "--key-id", del1["key_id"], "--priv-enc", del1["priv_enc_path"], "--pass-file", str(pass_f),
            )
            self.assertTrue(_cli(
                "verify-manifest", "--manifest", str(man_out), "--keyring", str(kr_out),
                "--pinned-root-fp", fp, "--artifacts-root", str(artifacts), "--min-version", "1",
            )["ok"])
            (artifacts / "agent.txt").write_bytes(b"tampered\n")
            _cli(
                "verify-manifest", "--manifest", str(man_out), "--keyring", str(kr_out),
                "--pinned-root-fp", fp, "--artifacts-root", str(artifacts), "--min-version", "1",
                expect_ok=False,
            )
            (artifacts / "agent.txt").write_bytes(raw_agent)

            # 7. backup & restore into clean dir
            bkp_f = base / "root_backup.tar.gz.enc"
            rst_dir = base / "restore_check"
            _cli("backup", "--src-dir", str(custody), "--out", str(bkp_f), "--pass-file", str(pass_f))
            rst = _cli("restore", "--in", str(bkp_f), "--dest-dir", str(rst_dir), "--pass-file", str(pass_f))
            self.assertTrue(rst["ok"])

            # 8. Revoke v1 & sign replacement delegation v2 using the RESTORED encrypted root key!
            restored_root_priv = rst_dir / "rtz-root-cli.priv.enc.pem"
            kr_v2_body = {
                **kr_body,
                "version": 2,
                "delegated_keys": [
                    {**kr_body["delegated_keys"][0], "status": "revoked"},
                    {
                        "key_id": del2["key_id"],
                        "algorithm": signing.ALG_ML_DSA_65,
                        "status": "active",
                        "scopes": ["distribution_signer", "checkpoint_signer"],
                        "expires_utc": (now + timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "public_key_pem": Path(del2["pub_path"]).read_text(encoding="utf-8"),
                    },
                ],
            }
            kr_v2_in = base / "draft_kr_v2.json"
            kr_v2_out = base / "signed_keyring_v2.json"
            kr_v2_in.write_text(json.dumps(kr_v2_body, indent=2), encoding="utf-8")
            _cli(
                "sign-keyring", "--in", str(kr_v2_in), "--out", str(kr_v2_out),
                "--root-key-id", root["key_id"], "--root-priv-enc", str(restored_root_priv),
                "--pass-file", str(pass_f),
            )
            vk2 = _cli("verify-keyring", "--keyring", str(kr_v2_out), "--pinned-root-fp", fp)
            self.assertEqual(vk2["delegated_key_ids"], ["rtz-del-v2"])
            self.assertEqual(vk2["revoked_key_ids"], ["rtz-del-v1"])
            # Revoked v1 checkpoint must now be rejected against keyring v2!
            _cli(
                "verify-checkpoint", "--checkpoint", str(cp_out), "--keyring", str(kr_v2_out),
                "--pinned-root-fp", fp, "--min-tree-size", "1244", expect_ok=False,
            )


if __name__ == "__main__":
    unittest.main()
