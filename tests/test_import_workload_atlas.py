# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools.import_workload_atlas."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

from tools import import_workload_atlas as iwa


class TestImportWorkloadAtlas(unittest.TestCase):
    def _make_zip(self, path: Path, *, tamper: bool = False) -> None:
        files = {
            "tables/source_manifest.csv": "source,revision,url,sha256_local_archive\nKernelBench,rev1,https://example.com,abc\n",
            "tables/rtz_research_leads.csv": (
                "id,proposal,source_table,source_key,objective,proof_obligation,related_races,url\n"
                "R01,Sparse idx,flashinfer_definitions,dsa_k,obj,obl,\"[\"\"ML025 1 mask\"\"]\",https://example.com\n"
                "R05,Skewed MoE,flashinfer_definitions,moe_k,obj,obl,\"[\"\"ML084 1 moe\"\"]\",https://example.com\n"
            ),
            "tables/flashinfer_workloads.csv": (
                "family,definition,uuid,input_discrepancy_in_trace\n"
                "moe,bad_moe_def,u1,True\n"
                "gqa_paged,ok_def,u2,\n"
            ),
        }
        sums = "\n".join(f"{hashlib.sha256(v.encode()).hexdigest()}  {k}" for k, v in files.items()) + "\n"
        if tamper:
            files["tables/flashinfer_workloads.csv"] += "moe,bad_moe_def,u3,True\n"
        with zipfile.ZipFile(path, "w") as zf:
            for k, v in files.items():
                zf.writestr(k, v)
            zf.writestr("SHA256SUMS", sums)

    def test_valid_import_and_quarantine(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            zp = Path(td) / "wl.zip"
            op = Path(td) / "open.json"
            self._make_zip(zp)
            op.write_text(json.dumps({"races": [{"race_id": "ML025", "spec_version": 1}]}), encoding="utf-8")
            rep = iwa.build_disposition_report(zp, op)
            self.assertEqual(rep["integrity"], {"checked": 3, "bad": 0})
            self.assertFalse(rep["executes_upstream_code"])
            self.assertEqual(rep["quarantined_conflicting_rows"]["count"], 1)
            self.assertEqual(rep["quarantined_conflicting_rows"]["definitions"], ["bad_moe_def"])
            self.assertEqual(rep["summary"]["original_leads"], 2)
            self.assertEqual(rep["summary"]["net_new_leads"], 8)
            self.assertEqual(rep["licences"]["FlashInfer"]["status"], "verify_before_redistributing_excerpts")

    def test_tampered_zip_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            zp = Path(td) / "bad.zip"
            op = Path(td) / "open.json"
            self._make_zip(zp, tamper=True)
            op.write_text(json.dumps({"races": []}), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA256SUMS verification failed"):
                iwa.build_disposition_report(zp, op)


if __name__ == "__main__":
    unittest.main()
