# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive verification suite for Anti-Saturation Stream B (16 packages / 48 cases)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import tomllib
import unittest

from challenges.packages import PACKAGE_SCHEMA_PATH, _load_toml_package, compute_live_maturity
from challenges.registry.validator import load_json_strict, validate_against_schema
from checkers import replay
from checkers.bean import sbean
from tools.audit_headroom import OPEN_RACES_PATH, build_headroom_report
from tools.build_antisat_stream_b import (
    STAGED_OUT_PATH,
    STANDARD_AXIOMS,
    _verify_cc_open_headroom,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

V2_SUCCESSORS: tuple[str, ...] = (
    "C05", "Q05", "P02", "P03", "P04",
    "ML063", "ML086", "ML084", "ML087", "ML097",
)
NEW_V1_RACES: tuple[str, ...] = (
    "ML240", "ML241", "ML242", "ML243", "ML244", "ML245",
)
ALL_TARGETS: tuple[tuple[str, int], ...] = (
    tuple((rid, 2) for rid in V2_SUCCESSORS)
    + tuple((rid, 1) for rid in NEW_V1_RACES)
)
JOINT_CC_RACES: tuple[str, ...] = ("ML084", "ML087", "ML097")


def _has_lean() -> bool:
    if shutil.which("lean"):
        return True
    return (Path.home() / ".elan" / "bin" / "lean").is_file()


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _fingerprint(checker_family: str, alg_submode: object, spec_data: dict) -> str:
    return hashlib.sha256(
        json.dumps(
            {"checker_family": checker_family, "alg_submode": alg_submode, "spec_data": spec_data},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()


def _fingerprint_nosub(checker_family: str, spec_data: dict) -> str:
    return hashlib.sha256(
        json.dumps(
            {"checker_family": checker_family, "spec_data": spec_data},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()


def _assert_pure_ascii_bytes(raw: bytes, label: str) -> None:
    for idx, b in enumerate(raw):
        if b == 0x0A:
            continue
        if b < 0x20 or b > 0x7E:
            raise AssertionError(f"{label}: disallowed byte 0x{b:02X} at offset {idx}")


class TestAntisatStreamB(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.staged_entries = json.loads(STAGED_OUT_PATH.read_text(encoding="utf-8"))
        cls.staged_by_id = {str(e["race_id"]): e for e in cls.staged_entries}
        cls.pkg_schema = load_json_strict(PACKAGE_SCHEMA_PATH)

    def _build_temp_open_races_file(self, td: Path) -> Path:
        replace_ids = set(self.staged_by_id.keys())
        merged = [r for r in self.open_doc["races"] if r["race_id"] not in replace_ids]
        merged.extend(self.staged_entries)
        tmp_doc = dict(self.open_doc)
        tmp_doc["races"] = sorted(merged, key=lambda r: r["race_id"])
        tmp_path = td / "open_races.json"
        tmp_path.write_text(json.dumps(tmp_doc), encoding="utf-8")
        return tmp_path

    def test_staged_json_exact_allocation_and_schema(self) -> None:
        self.assertIsInstance(self.staged_entries, list)
        self.assertEqual(len(self.staged_entries), 16)
        expected_ids = [rid for rid, _ in ALL_TARGETS]
        self.assertEqual([e["race_id"] for e in self.staged_entries], expected_ids)
        total_cases = 0
        for rid, sv in ALL_TARGETS:
            e = self.staged_by_id[rid]
            self.assertEqual(int(e["spec_version"]), sv)
            self.assertEqual(e["version"], f"v{sv}")
            self.assertEqual(e["package_path"], f"challenges/{rid}/v{sv}")
            self.assertEqual(len(e["cases"]), 3)
            self.assertEqual(e["baseline_total_cost"], sum(c["baseline_cost"] for c in e["cases"]))
            self.assertEqual(e["reference_total_cost"], sum(c["reference_cost"] for c in e["cases"]))
            self.assertLess(e["reference_total_cost"], e["baseline_total_cost"])
            for c in e["cases"]:
                self.assertLess(int(c["reference_cost"]), int(c["baseline_cost"]))
                total_cases += 1
        self.assertEqual(total_cases, 48)

    def test_all_required_files_present_ascii_and_schema_valid(self) -> None:
        for rid, sv in ALL_TARGETS:
            ver = f"v{sv}"
            pkg_dir = REPO_ROOT / "challenges" / rid / ver
            with self.subTest(race=f"{rid} {ver}"):
                self.assertTrue(pkg_dir.is_dir(), f"Missing {pkg_dir}")
                for rel in (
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
                    p = pkg_dir / rel
                    self.assertTrue(p.is_file() and p.stat().st_size > 0, f"Missing/empty {p}")

                # Pure ASCII agent.txt (0x20..0x7E and '\n' ONLY)
                _assert_pure_ascii_bytes((pkg_dir / "agent.txt").read_bytes(), f"{rid}/{ver}/agent.txt")
                _assert_pure_ascii_bytes((pkg_dir / "challenge.toml").read_bytes(), f"{rid}/{ver}/challenge.toml")
                _assert_pure_ascii_bytes((pkg_dir / "README.md").read_bytes(), f"{rid}/{ver}/README.md")

                # Validate challenge.toml against schema
                meta = _load_toml_package(pkg_dir)
                validate_against_schema(meta, self.pkg_schema, path=f"{rid}/{ver}/challenge.toml")
                self.assertEqual(meta["race_id"], rid)
                self.assertEqual(meta["version"], ver)

                # Validate cases.json and manifest.json
                cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
                self.assertEqual(cases_doc["race_id"], rid)
                self.assertEqual(int(cases_doc["spec_version"]), sv)
                self.assertEqual(len(cases_doc["cases"]), 3)

                manifest_doc = json.loads((pkg_dir / "manifest.json").read_text(encoding="utf-8"))
                self.assertEqual(manifest_doc["race_id"], rid)
                self.assertEqual(int(manifest_doc["spec_version"]), sv)
                self.assertEqual(len(manifest_doc["baselines"]), 3)
                self.assertEqual(len(manifest_doc["references"]), 3)

                for c in cases_doc["cases"]:
                    cid = c["case_id"]
                    self.assertTrue((pkg_dir / "baselines" / f"baseline_{cid}.sbean").is_file())
                    self.assertTrue((pkg_dir / "examples" / f"reference_{cid}.sbean").is_file())
                    self.assertLess(int(c["reference_cost"]), int(c["baseline_cost"]))

                # Validate live maturity >= 3 (FORMALISED) from evidence_record.json
                lvl, label = compute_live_maturity(pkg_dir, has_spec=True)
                self.assertGreaterEqual(lvl, 3, f"{rid} {ver} live maturity={lvl} ({label})")

    def test_v1_historical_directories_preserved_untouched(self) -> None:
        for rid in V2_SUCCESSORS:
            v1_dir = REPO_ROOT / "challenges" / rid / "v1"
            self.assertTrue((v1_dir / "cases.json").is_file(), f"Missing frozen v1 for {rid}")
            self.assertTrue((v1_dir / "challenge.toml").is_file())

    def test_zero_spec_fingerprint_collisions_across_entire_catalogue(self) -> None:
        staged_ids = {str(e["race_id"]) for e in self.staged_entries}
        seen: dict[str, str] = {}
        seen_nosub: dict[str, str] = {}
        for r in self.open_doc["races"]:
            if str(r["race_id"]) in staged_ids:
                continue
            for c in r.get("cases") or []:
                fp = _fingerprint(str(r["checker_family"]), r.get("alg_submode"), c["spec_data"])
                fp2 = _fingerprint_nosub(str(r["checker_family"]), c["spec_data"])
                seen[fp] = f"{r['race_id']} {r['version']} {c['case_id']}"
                seen_nosub[fp2] = f"{r['race_id']} {r['version']} {c['case_id']}"

        for rid in V2_SUCCESSORS:
            v1_doc = json.loads((REPO_ROOT / "challenges" / rid / "v1" / "cases.json").read_text(encoding="utf-8"))
            for c in v1_doc["cases"]:
                fp = _fingerprint(str(v1_doc["checker_family"]), v1_doc.get("alg_submode"), c["spec_data"])
                fp2 = _fingerprint_nosub(str(v1_doc["checker_family"]), c["spec_data"])
                seen[fp] = f"{rid} v1 {c['case_id']}"
                seen_nosub[fp2] = f"{rid} v1 {c['case_id']}"

        for entry in self.staged_entries:
            for c in entry["cases"]:
                fp = _fingerprint(str(entry["checker_family"]), entry.get("alg_submode"), c["spec_data"])
                fp2 = _fingerprint_nosub(str(entry["checker_family"]), c["spec_data"])
                self.assertNotIn(fp, seen, f"Duplicate fingerprint: {c['case_id']} vs {seen.get(fp)}")
                self.assertNotIn(fp2, seen_nosub, f"Duplicate spec_data: {c['case_id']} vs {seen_nosub.get(fp2)}")
                seen[fp] = f"{entry['race_id']} {entry['version']} {c['case_id']}"
                seen_nosub[fp2] = f"{entry['race_id']} {entry['version']} {c['case_id']}"

    def test_evidence_records_and_all_sbean_lowerings_and_negative_rejections(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_test_asb_") as td:
            tmp_open = self._build_temp_open_races_file(Path(td))
            for entry in self.staged_entries:
                rid = entry["race_id"]
                ver = entry["version"]
                pkg_dir = REPO_ROOT / entry["package_path"]
                ev = json.loads((pkg_dir / "evidence_record.json").read_text(encoding="utf-8"))
                self.assertTrue(ev["recorded_checks"]["proof_replayed_ok"])
                self.assertTrue(ev["recorded_checks"]["axioms_clean"])
                lv = ev["lean_verification"]
                self.assertEqual(lv["lean_version"], "4.14.0")
                self.assertTrue(lv["negative_fixture_rejected"])
                self.assertTrue(set(lv["axioms"]).issubset(STANDARD_AXIOMS))
                ev_by_cid = {vc["case_id"]: vc for vc in lv["verified_cases"]}
                self.assertEqual(len(ev_by_cid), 3)

                for c in entry["cases"]:
                    cid = c["case_id"]
                    vc = ev_by_cid[cid]
                    self.assertTrue(set(vc["baseline_axioms"]).issubset(STANDARD_AXIOMS))
                    self.assertTrue(set(vc["reference_axioms"]).issubset(STANDARD_AXIOMS))
                    for label, rel in (
                        ("baseline", f"baselines/baseline_{cid}.sbean"),
                        ("reference", f"examples/reference_{cid}.sbean"),
                    ):
                        raw = (pkg_dir / rel).read_text(encoding="utf-8")
                        self.assertEqual(_sha256_text(raw), vc[f"{label}_sbean_sha256"])
                        vres = sbean.validate_sbean(raw, open_races_path=tmp_open)
                        self.assertTrue(vres.valid, f"{rid}/{rel}: {vres.reason}")
                        low = sbean.lower_sbean_to_race_ir(raw, open_races_path=tmp_open)
                        ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertTrue(ok, f"{rid}/{rel} snippet failed: {err}")
                        self.assertEqual(cost, c[f"{label}_cost"])
                        self.assertEqual(cost, vc[f"{label}_cost"])

                inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
                self.assertEqual(_sha256_text(inv_raw), lv["negative_sbean_sha256"])
                try:
                    vres = sbean.validate_sbean(inv_raw, open_races_path=tmp_open)
                    if vres.valid:
                        low = sbean.lower_sbean_to_race_ir(inv_raw, open_races_path=tmp_open)
                        ok, _, _, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertFalse(ok, f"{rid} negative fixture unexpectedly accepted!")
                except sbean.SBeanError:
                    pass

    def test_joint_comm_compute_and_all_staged_not_proven_optimal_in_audit_headroom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_hr_asb_") as td:
            # Build minimal open_races doc containing ONLY our 16 staged entries so build_headroom_report is instant!
            tmp_doc = dict(self.open_doc)
            tmp_doc["races"] = list(self.staged_entries)
            tmp_open = Path(td) / "open_races.json"
            tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")
            hr = build_headroom_report(open_races_path=tmp_open)

            for rid, sv in ALL_TARGETS:
                rhr = hr["by_race_id"][rid]
                self.assertEqual(int(rhr["spec_version"]), sv)
                self.assertNotEqual(rhr["headroom_status"], "PROVEN_OPTIMAL", f"{rid} v{sv} unexpectedly PROVEN_OPTIMAL!")
                self.assertEqual(len(rhr["assignable_case_ids"]), 3)
                self.assertTrue(rhr["bot_eligible"])
                for cid, chr_case in rhr["cases"].items():
                    self.assertNotEqual(chr_case["headroom_status"], "PROVEN_OPTIMAL", f"{cid} unexpectedly PROVEN_OPTIMAL!")
                    self.assertTrue(chr_case["bot_eligible"])

        # Explicit mathematical headroom check on all 3 JointCommComputeSchedule v2 races
        for rid in JOINT_CC_RACES:
            entry = self.staged_by_id[rid]
            for c in entry["cases"]:
                lbs = _verify_cc_open_headroom(c["case_id"], c["spec_data"], int(c["reference_cost"]))
                self.assertGreater(int(c["reference_cost"]), lbs["compute_lb"])
                self.assertGreater(int(c["reference_cost"]), lbs["cp_lb"])

    @unittest.skipUnless(_has_lean(), "Lean 4.14.0 binary not available")
    def test_live_lean_replay_spot_check_across_all_families(self) -> None:
        """Live Lean 4.14.0 replay across one representative race per verifier family + negative check."""
        spot_ids = ("C05", "P02", "ML063", "ML086", "ML084", "ML087", "ML097", "ML240", "ML242", "ML243", "ML245")
        with tempfile.TemporaryDirectory(prefix="rtz_live_lean_asb_") as td:
            tmp_open = self._build_temp_open_races_file(Path(td))
            for rid in spot_ids:
                entry = self.staged_by_id[rid]
                pkg_dir = REPO_ROOT / entry["package_path"]
                c0 = entry["cases"][0]
                with self.subTest(race=rid):
                    ref_raw = (pkg_dir / "reference.sbean").read_bytes()
                    rec = replay.verify_sbean_bytes(ref_raw, open_races_path=tmp_open)
                    self.assertTrue(rec.get("accepted"), f"{rid} live Lean failed: {rec}")
                    self.assertEqual(rec.get("cost"), c0["reference_cost"])
                    self.assertTrue(set(rec.get("axioms") or []).issubset(STANDARD_AXIOMS))

                    inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_bytes()
                    irec = replay.verify_sbean_bytes(inv_raw, open_races_path=tmp_open)
                    self.assertFalse(irec.get("accepted"), f"{rid} negative fixture accepted by Lean!")


if __name__ == "__main__":
    unittest.main()
