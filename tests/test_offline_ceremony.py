# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the encrypted offline ML-DSA-65 ceremony kit (disposable keys only)."""

from __future__ import annotations

from pathlib import Path
import tempfile
import unittest

from transparency import offline_ceremony as oc, signing


@unittest.skipUnless(signing.supports_ml_dsa_65(), "OpenSSL >= 3.5 with ML-DSA-65 required")
class TestOfflineCeremonyKit(unittest.TestCase):
    def test_full_disposable_lifecycle_rehearsal(self) -> None:
        rep = oc.rehearse_full_lifecycle()
        self.assertTrue(rep["ok"])
        self.assertTrue(rep["rehearsal_only"])
        self.assertFalse(rep["production_root_generated"])
        self.assertTrue(rep["root_encrypted_at_rest"])
        self.assertTrue(rep["dist_manifest_verified"])
        self.assertTrue(rep["restored_keyring_verified"])
        self.assertTrue(rep["renewal_warning_triggered_at_day_75"])
        self.assertEqual(len(rep["kit_checksums"]), len(oc.KIT_FILES))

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


if __name__ == "__main__":
    unittest.main()
