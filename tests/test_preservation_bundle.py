# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for `tools/preservation_bundle.py` (secret scan, immutability, anti-rollback)."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from tools import preservation_bundle as pb


class TestPreservationBundle(unittest.TestCase):
    def _seed_repo(self, root: Path, *, entries: int = 2, ledger_lines: int = 2, ts: str = "2026-12-31T10:00:00Z") -> None:
        (root / "events").mkdir(parents=True, exist_ok=True)
        (root / "snapshots/public").mkdir(parents=True, exist_ok=True)
        (root / "events/ledger.jsonl").write_text(
            "\n".join(json.dumps({"seq": i}) for i in range(ledger_lines)) + "\n",
            encoding="utf-8",
        )
        (root / "snapshots/public/snapshot.json").write_text(
            json.dumps({
                "generated_at": ts,
                "entries": [{"id": f"E{i}"} for i in range(entries)],
                "open_races": [{"id": "N03"}],
            }),
            encoding="utf-8",
        )

    def test_build_verify_and_immutability(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            arch = Path(td) / "arch_1"
            self._seed_repo(repo)
            m = pb.build_archive(repo_root=repo, out_dir=arch)
            self.assertFalse(m["auto_trust_on_primary_outage"])
            self.assertEqual(m["stats"]["ledger_lines"], 2)
            ver = pb.verify_archive(archive_dir=arch)
            self.assertTrue(ver["ok"])

            # Immutability: rebuilding into existing dir must fail closed.
            with self.assertRaisesRegex(pb.PreservationError, "already exists"):
                pb.build_archive(repo_root=repo, out_dir=arch)

    def test_rejects_secrets_and_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            self._seed_repo(repo)
            (repo / "events/ledger.jsonl").write_text("leaked ghp_123456789012345678901234567890\n", encoding="utf-8")
            with self.assertRaisesRegex(pb.PreservationError, "secret"):
                pb.build_archive(repo_root=repo, out_dir=Path(td) / "arch_bad")

            self._seed_repo(repo)
            arch = Path(td) / "arch_tamper"
            pb.build_archive(repo_root=repo, out_dir=arch)
            (arch / "events/ledger.jsonl").write_text("tampered\n", encoding="utf-8")
            with self.assertRaisesRegex(pb.PreservationError, "SHA-256 mismatch"):
                pb.verify_archive(archive_dir=arch)

    def test_rejects_rollback_and_auto_trust(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r1 = Path(td) / "r1"
            r2 = Path(td) / "r2"
            a1 = Path(td) / "a1"
            a2 = Path(td) / "a2"
            self._seed_repo(r1, entries=5, ledger_lines=5, ts="2026-12-31T12:00:00Z")
            self._seed_repo(r2, entries=4, ledger_lines=4, ts="2026-12-31T11:00:00Z")
            pb.build_archive(repo_root=r1, out_dir=a1)
            with self.assertRaisesRegex(pb.PreservationError, "Rollback detected"):
                pb.build_archive(repo_root=r2, out_dir=a2, prev_manifest_path=a1 / pb.MANIFEST_NAME)

            # Mutating auto_trust_on_primary_outage to true must fail verification.
            mp = a1 / pb.MANIFEST_NAME
            doc = json.loads(mp.read_text(encoding="utf-8"))
            doc["auto_trust_on_primary_outage"] = True
            mp.write_text(json.dumps(doc), encoding="utf-8")
            with self.assertRaisesRegex(pb.PreservationError, "auto_trust_on_primary_outage"):
                pb.verify_archive(archive_dir=a1)


if __name__ == "__main__":
    unittest.main()
