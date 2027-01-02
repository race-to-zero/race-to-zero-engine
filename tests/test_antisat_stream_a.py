#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive validation suite for Anti-Saturation Stream A (ML228-ML239, 36 cases)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import tomllib
import unittest
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean
from tools.audit_headroom import VALID_CONTRACT_CLASSIFICATIONS, compute_executable_shape
from tools.build_antisat_stream_a import (
    OPEN_RACES_PATH,
    STAGED_OUT_PATH,
    STANDARD_AXIOMS,
    _bilinear_structural_sig,
    _fingerprint_case,
)

EXPECTED_RACES: list[tuple[str, str]] = [
    ("ML228", "BilinearTensor"),
    ("ML229", "BilinearTensor"),
    ("ML230", "BilinearTensor"),
    ("ML231", "BilinearTensor"),
    ("ML232", "StructuredFactorCircuit"),
    ("ML233", "StructuredFactorCircuit"),
    ("ML234", "HadamardOrthogonalCircuit"),
    ("ML235", "HadamardOrthogonalCircuit"),
    ("ML236", "FusionRematDAG"),
    ("ML237", "FusionRematDAG"),
    ("ML238", "ArithmeticCircuit"),
    ("ML239", "ComparatorNetwork"),
]


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _is_pure_ascii(raw: bytes) -> bool:
    for b in raw:
        if b == 10:
            continue
        if b < 0x20 or b > 0x7E:
            return False
    return True


class TestAntiSatStreamA(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.staged: list[dict[str, Any]] = json.loads(STAGED_OUT_PATH.read_text(encoding="utf-8"))
        cls.staged_by_id: dict[str, dict[str, Any]] = {str(r["race_id"]): r for r in cls.staged}

    def test_staged_count_and_allocation(self) -> None:
        self.assertEqual(len(self.staged), 12)
        got = [(r["race_id"], r["checker_family"]) for r in self.staged]
        self.assertEqual(got, EXPECTED_RACES)
        total_cases = sum(len(r["cases"]) for r in self.staged)
        self.assertEqual(total_cases, 36)
        for r in self.staged:
            self.assertEqual(r["spec_version"], 1)
            self.assertEqual(r["version"], "v1")
            self.assertEqual(len(r["cases"]), 3)
            self.assertEqual(r["licence"], "Apache-2.0")
            self.assertEqual(r["production_clearance"], "cleared_clean_room_apache2")
            self.assertIs(r["requires_backward"], False)
            self.assertIs(r["timing_only"], False)
            self.assertIn(r["contract_classification"], VALID_CONTRACT_CLASSIFICATIONS)

    def test_zero_duplicates_against_full_catalogue(self) -> None:
        staged_ids = {str(r["race_id"]) for r in self.staged}
        open_ids = {str(r["race_id"]) for r in self.open_doc["races"]}
        seen_fp: dict[str, str] = {}
        seen_bilin: dict[str, str] = {}
        for r in self.open_doc["races"]:
            if str(r["race_id"]) in staged_ids:
                continue
            fam = str(r["checker_family"])
            sub = r.get("alg_submode")
            for c in r.get("cases") or []:
                seen_fp[_fingerprint_case(fam, sub, c["spec_data"])] = f"{r['race_id']}/{c['case_id']}"
                if fam == "BilinearTensor":
                    seen_bilin[_bilinear_structural_sig(c["spec_data"])] = f"{r['race_id']}/{c['case_id']}"

        for r in self.staged:
            rid = str(r["race_id"])
            self.assertIn(rid, open_ids, f"{rid} must be present in open_races.json")
            fam = str(r["checker_family"])
            sub = r.get("alg_submode")
            for c in r["cases"]:
                cid = str(c["case_id"])
                fp = _fingerprint_case(fam, sub, c["spec_data"])
                self.assertNotIn(fp, seen_fp, f"{cid} duplicates {seen_fp.get(fp)}")
                seen_fp[fp] = f"{rid}/{cid}"
                if fam == "BilinearTensor":
                    sig = _bilinear_structural_sig(c["spec_data"])
                    self.assertNotIn(sig, seen_bilin, f"{cid} BilinearTensor signature collides with {seen_bilin.get(sig)}")
                    seen_bilin[sig] = f"{rid}/{cid}"

    def test_package_files_schemas_and_ascii_hygiene(self) -> None:
        for rid, _fam in EXPECTED_RACES:
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            self.assertTrue(pkg_dir.is_dir(), f"Missing {pkg_dir}")
            validate_challenge_package(pkg_dir)

            for req in (
                "challenge.toml",
                "agent.txt",
                "README.md",
                "cases.json",
                "manifest.json",
                "baseline.sbean",
                "reference.sbean",
                "tests/invalid_case1.sbean",
                "tests/manifest.json",
                "evidence_record.json",
            ):
                p = pkg_dir / req
                self.assertTrue(p.is_file(), f"{rid}: missing {req}")
                self.assertFalse(p.is_symlink(), f"{rid}: symlink forbidden {req}")

            # Pure ASCII check on agent.txt, challenge.toml, README.md
            for ascii_rel in ("agent.txt", "challenge.toml", "README.md"):
                raw = (pkg_dir / ascii_rel).read_bytes()
                self.assertTrue(_is_pure_ascii(raw), f"{rid}/{ascii_rel} contains non-ASCII bytes")

            toml_data = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
            entry = self.staged_by_id[rid]
            self.assertEqual(toml_data["race_id"], rid)
            self.assertEqual(toml_data["spec"]["contract_classification"], entry["contract_classification"])
            self.assertEqual(toml_data["spec"]["executable_scope_note"], entry["executable_scope_note"])

            cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
            self.assertEqual(cases_doc["race_id"], rid)
            self.assertEqual(len(cases_doc["cases"]), 3)
            for c in entry["cases"]:
                cid = c["case_id"]
                self.assertTrue((pkg_dir / "baselines" / f"baseline_{cid}.sbean").is_file())
                self.assertTrue((pkg_dir / "examples" / f"reference_{cid}.sbean").is_file())
                self.assertEqual(c["shape"], compute_executable_shape(c), f"{cid} shape mismatch")
                self.assertLess(int(c["reference_cost"]), int(c["baseline_cost"]), f"{cid} ref >= base")

            self.assertEqual(
                entry["baseline_total_cost"],
                sum(int(c["baseline_cost"]) for c in entry["cases"]),
            )
            self.assertEqual(
                entry["reference_total_cost"],
                sum(int(c["reference_cost"]) for c in entry["cases"]),
            )

    def test_sbean_lowering_and_python_semantic_verifier_all_84_artifacts(self) -> None:
        tmp_doc = dict(self.open_doc)
        tmp_doc["races"] = [r for r in self.open_doc["races"] if r["race_id"] not in self.staged_by_id] + list(self.staged)
        with tempfile.TemporaryDirectory(prefix="rtz_test_a_") as td:
            tmp_open = Path(td) / "open_races.json"
            tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

            for rid, _fam in EXPECTED_RACES:
                pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
                entry = self.staged_by_id[rid]
                for c in entry["cases"]:
                    cid = c["case_id"]
                    for lbl, rel, exp_cost in (
                        ("baseline", f"baselines/baseline_{cid}.sbean", int(c["baseline_cost"])),
                        ("reference", f"examples/reference_{cid}.sbean", int(c["reference_cost"])),
                    ):
                        raw = (pkg_dir / rel).read_text(encoding="utf-8")
                        val = sbean.validate_sbean(raw, open_races_path=tmp_open)
                        self.assertTrue(val.valid, f"{cid} {lbl} validate_sbean failed: {val.reason}")
                        low = sbean.lower_sbean_to_race_ir(raw, open_races_path=tmp_open)
                        ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertTrue(ok, f"{cid} {lbl} semantic check failed: {err}")
                        self.assertEqual(cost, exp_cost, f"{cid} {lbl} cost {cost} != {exp_cost}")

                # Negative fixture MUST fail semantic verification
                inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
                low_inv = sbean.lower_sbean_to_race_ir(inv_raw, open_races_path=tmp_open)
                ok_inv, _, _, _, _, _ = replay._build_open_race_snippet(entry, low_inv.ir_dict["plan"])
                self.assertFalse(ok_inv, f"{rid} negative fixture unexpectedly accepted")

    def test_evidence_records_match_live_lean_4_14_0_and_hashes(self) -> None:
        for rid, _fam in EXPECTED_RACES:
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            entry = self.staged_by_id[rid]
            ev = json.loads((pkg_dir / "evidence_record.json").read_text(encoding="utf-8"))
            self.assertEqual(ev["race_id"], rid)
            self.assertEqual(ev["version"], "v1")
            rc = ev["recorded_checks"]
            self.assertTrue(rc["reference_executed_ok"])
            self.assertTrue(rc["baseline_executed_ok"])
            self.assertTrue(rc["proof_replayed_ok"])
            self.assertTrue(rc["axioms_clean"])
            lv = ev["lean_verification"]
            self.assertEqual(lv["lean_version"], "4.14.0")
            self.assertTrue(lv["negative_fixture_rejected"])
            inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
            self.assertEqual(lv["negative_sbean_sha256"], _sha256_text(inv_raw))
            self.assertEqual(len(lv["verified_cases"]), 3)
            for c, vc in zip(entry["cases"], lv["verified_cases"]):
                cid = c["case_id"]
                self.assertEqual(vc["case_id"], cid)
                self.assertEqual(vc["baseline_cost"], int(c["baseline_cost"]))
                self.assertEqual(vc["reference_cost"], int(c["reference_cost"]))
                self.assertLess(vc["reference_cost"], vc["baseline_cost"])
                self.assertTrue(set(vc["baseline_axioms"]).issubset(STANDARD_AXIOMS))
                self.assertTrue(set(vc["reference_axioms"]).issubset(STANDARD_AXIOMS))
                b_raw = (pkg_dir / "baselines" / f"baseline_{cid}.sbean").read_text(encoding="utf-8")
                r_raw = (pkg_dir / "examples" / f"reference_{cid}.sbean").read_text(encoding="utf-8")
                self.assertEqual(vc["baseline_sbean_sha256"], _sha256_text(b_raw))
                self.assertEqual(vc["reference_sbean_sha256"], _sha256_text(r_raw))

    def test_live_lean_4_14_0_replay_spotcheck(self) -> None:
        """Live Lean 4.14.0 replay spot-check covering positive acceptance & negative rejection."""
        tmp_doc = dict(self.open_doc)
        tmp_doc["races"] = [r for r in self.open_doc["races"] if r["race_id"] not in self.staged_by_id] + list(self.staged)
        with tempfile.TemporaryDirectory(prefix="rtz_live_spot_") as td:
            tmp_open = Path(td) / "open_races.json"
            tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

            # Spot-check ML239-1 reference (accepted) and ML239 negative fixture (rejected)
            ref_raw = (REPO_ROOT / "challenges" / "ML239" / "v1" / "examples" / "reference_ML239-1.sbean").read_bytes()
            rrec = replay.verify_sbean_bytes(ref_raw, open_races_path=tmp_open)
            self.assertTrue(rrec.get("accepted"), f"ML239-1 live Lean replay failed: {rrec}")
            self.assertEqual(rrec.get("cost"), self.staged_by_id["ML239"]["cases"][0]["reference_cost"])
            self.assertTrue(set(rrec.get("axioms") or []).issubset(STANDARD_AXIOMS))

            inv_raw = (REPO_ROOT / "challenges" / "ML239" / "v1" / "tests" / "invalid_case1.sbean").read_bytes()
            irec = replay.verify_sbean_bytes(inv_raw, open_races_path=tmp_open)
            self.assertIs(irec.get("accepted"), False, f"ML239 negative fixture accepted: {irec}")


if __name__ == "__main__":
    unittest.main()
