# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive package integrity, deduplication, and LIVE Lean 4.14.0 replay tests
for Anti-Saturation Stream C (14 Tier 4-5 frontier races: ML246-ML259, 42 cases).
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
from pathlib import Path
import tempfile
import tomllib
import unittest

from checkers.bean.sbean import (
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    validate_sbean,
)
from checkers.replay import verify_sbean_bytes
from tools.equivalence_audit import fingerprint_case

REPO_ROOT = Path(__file__).resolve().parent.parent
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
STAGED_PATH = REPO_ROOT / "challenges" / "staged_antisat_stream_c.json"
EXPECTED_RACE_IDS = [f"ML{i}" for i in range(246, 260)]
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
VALID_CLASSIFICATIONS = {
    "complete_problem",
    "mathematical_subproblem",
    "scheduling_abstraction",
    "microbenchmark",
    "tutorial",
}


def _sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _sha256_json(obj: object) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_pure_ascii(raw: bytes) -> bool:
    return all(b == 10 or (0x20 <= b <= 0x7E) for b in raw)


def _make_merged_open_races(tmp_dir: Path) -> Path:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    staged = json.loads(STAGED_PATH.read_text(encoding="utf-8"))
    staged_ids = {r["race_id"] for r in staged}
    merged = dict(open_doc)
    merged["races"] = [r for r in open_doc["races"] if r["race_id"] not in staged_ids] + staged
    out = tmp_dir / "open_races.json"
    out.write_text(json.dumps(merged), encoding="utf-8")
    return out


class TestAntisatStreamCPackagesAndDedup(unittest.TestCase):
    """Verify all 14 packages, 42 cases, pure-ASCII agent.txt, TOML, manifests, evidence, and 0 collisions."""

    def test_staged_entries_and_zero_duplicates(self) -> None:
        self.assertTrue(STAGED_PATH.is_file(), f"Missing {STAGED_PATH}")
        staged = json.loads(STAGED_PATH.read_text(encoding="utf-8"))
        self.assertIsInstance(staged, list, "staged_antisat_stream_c.json must be a JSON list")
        self.assertEqual(len(staged), 14)
        self.assertEqual([r["race_id"] for r in staged], EXPECTED_RACE_IDS)

        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        existing_rids = {r["race_id"] for r in open_doc["races"]}

        # Collect fingerprints across entire existing catalogue
        seen_spec: dict[str, str] = {}
        seen_perm: dict[str, str] = {}
        seen_full: dict[str, str] = {}
        staged_ids = {str(e["race_id"]) for e in staged}
        for r in open_doc["races"]:
            if str(r["race_id"]) in staged_ids:
                continue
            for c in r.get("cases") or []:
                sp = _sha256_json({
                    "checker_family": r["checker_family"],
                    "alg_submode": r.get("alg_submode"),
                    "spec_data": c["spec_data"],
                })
                seen_spec[sp] = f"{r['race_id']}/{c['case_id']}"
                fp = fingerprint_case(r, c)
                seen_perm[fp["perm_core_sha256"]] = f"{r['race_id']}/{c['case_id']}"
                seen_full[fp["full_sha256"]] = f"{r['race_id']}/{c['case_id']}"

        total_cases = 0
        for entry in staged:
            rid = entry["race_id"]
            self.assertIn(rid, existing_rids, f"{rid} must be present in open_races.json")
            self.assertEqual(entry["spec_version"], 1)
            self.assertEqual(entry["version"], "v1")
            self.assertEqual(entry["activation_status"], "open")
            self.assertEqual(entry["lifecycle_state"], "open")
            self.assertEqual(entry["licence"], "Apache-2.0")
            self.assertIn(entry["contract_classification"], VALID_CLASSIFICATIONS)
            self.assertTrue(entry["executable_scope_note"].strip())
            self.assertFalse(entry["workload_provenance"]["proprietary_code_copied"])
            self.assertEqual(len(entry["cases"]), 3)

            for c in entry["cases"]:
                cid = c["case_id"]
                total_cases += 1
                self.assertIn(c["difficulty_tier"], {"Tier 4", "Tier 5"}, f"{cid} must be Tier 4-5")
                self.assertLess(
                    c["reference_cost"],
                    c["baseline_cost"],
                    f"{cid}: expected reference_cost < baseline_cost",
                )
                sp = _sha256_json({
                    "checker_family": entry["checker_family"],
                    "alg_submode": entry.get("alg_submode"),
                    "spec_data": c["spec_data"],
                })
                self.assertNotIn(sp, seen_spec, f"Spec collision on {cid} with {seen_spec.get(sp)}")
                seen_spec[sp] = f"{rid}/{cid}"

                fp = fingerprint_case(entry, c)
                self.assertNotIn(fp["perm_core_sha256"], seen_perm, f"perm_core collision on {cid}")
                self.assertNotIn(fp["full_sha256"], seen_full, f"full_sha collision on {cid}")
                seen_perm[fp["perm_core_sha256"]] = f"{rid}/{cid}"
                seen_full[fp["full_sha256"]] = f"{rid}/{cid}"

        self.assertEqual(total_cases, 42)

    def test_all_14_packages_files_toml_ascii_manifest_evidence_and_sbean(self) -> None:
        staged = json.loads(STAGED_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory(prefix="rtz_test_c_") as td:
            tmp_open = _make_merged_open_races(Path(td))

            for entry in staged:
                rid = entry["race_id"]
                pkg = REPO_ROOT / "challenges" / rid / "v1"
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
                    self.assertTrue((pkg / req).is_file(), f"Missing {pkg / req}")

                # Pure ASCII check on agent.txt (0x20..0x7E and \n ONLY)
                agent_raw = (pkg / "agent.txt").read_bytes()
                self.assertTrue(_is_pure_ascii(agent_raw), f"{rid}/v1/agent.txt contains non-ASCII bytes")
                self.assertGreater(len(agent_raw), 100)

                # Valid TOML matching ML180 schema
                toml_doc = tomllib.loads((pkg / "challenge.toml").read_text(encoding="utf-8"))
                self.assertEqual(toml_doc["race_id"], rid)
                self.assertEqual(toml_doc["version"], "v1")
                self.assertEqual(toml_doc["spec"]["contract_ref"], entry["lean_theorem"])
                self.assertEqual(toml_doc["spec"]["contract_classification"], entry["contract_classification"])
                self.assertEqual(toml_doc["spec"]["executable_scope_note"], entry["executable_scope_note"])
                self.assertEqual(toml_doc["artifacts"]["tests_manifest"], "tests/manifest.json")

                # Manifest digest check
                manifest = json.loads((pkg / "manifest.json").read_text(encoding="utf-8"))
                self.assertEqual(manifest["race_id"], rid)
                self.assertGreaterEqual(len(manifest["files"]), 14)
                for fobj in manifest["files"]:
                    fpath = pkg / fobj["path"]
                    self.assertTrue(fpath.is_file(), f"Manifest references missing file {fpath}")
                    raw = fpath.read_bytes()
                    self.assertEqual(len(raw), fobj["bytes"], f"Byte mismatch for {fpath}")
                    self.assertEqual(_sha256_bytes(raw), fobj["sha256"], f"SHA-256 mismatch for {fpath}")

                # Evidence record check
                ev = json.loads((pkg / "evidence_record.json").read_text(encoding="utf-8"))
                self.assertEqual(ev["race_id"], rid)
                self.assertEqual(ev["lean_version"], "4.14.0")
                self.assertTrue(set(ev["axioms"]).issubset(ALLOWED_AXIOMS))
                self.assertTrue(ev["negative_fixture"]["rejected"])
                self.assertEqual(len(ev["cases"]), 6)
                for ev_c in ev["cases"]:
                    self.assertTrue(ev_c["lean_replayed"])
                    self.assertTrue(set(ev_c["axioms"]).issubset(ALLOWED_AXIOMS))

                # Validate & lower every sbean file (baselines, references, invalid_case1)
                for idx, c in enumerate(entry["cases"]):
                    cid = c["case_id"]
                    b_path = pkg / "baselines" / f"baseline_{cid}.sbean"
                    r_path = pkg / "examples" / f"reference_{cid}.sbean"
                    self.assertTrue(b_path.is_file())
                    self.assertTrue(r_path.is_file())
                    for sp in (b_path, r_path):
                        txt = sp.read_text(encoding="utf-8")
                        val = validate_sbean(txt, open_races_path=tmp_open)
                        self.assertTrue(val.valid, f"validate_sbean failed on {sp}: {val.reason}")
                        canon, _ = canonicalize_sbean(txt)
                        self.assertEqual(canon, txt, f"{sp} is not canonical")
                        low = lower_sbean_to_race_ir(txt, open_races_path=tmp_open)
                        self.assertEqual(low.header_race, rid)
                        self.assertEqual(low.case_id, cid)
                    if idx == 0:
                        self.assertEqual((pkg / "baseline.sbean").read_text(encoding="utf-8"), b_path.read_text(encoding="utf-8"))
                        self.assertEqual((pkg / "reference.sbean").read_text(encoding="utf-8"), r_path.read_text(encoding="utf-8"))

                inv_txt = (pkg / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
                inv_val = validate_sbean(inv_txt, open_races_path=tmp_open)
                self.assertTrue(inv_val.valid, f"invalid_case1.sbean failed syntax validation on {rid}: {inv_val.reason}")
                inv_low = lower_sbean_to_race_ir(inv_txt, open_races_path=tmp_open)
                self.assertEqual(inv_low.header_race, rid)


class TestAntisatStreamCLiveLeanReplay(unittest.TestCase):
    """LIVE Lean 4.14.0 verification across all 14 races (positive + negative)."""

    def test_all_14_races_live_lean_positive_and_negative(self) -> None:
        import os
        staged = json.loads(STAGED_PATH.read_text(encoding="utf-8"))
        verify_all = os.environ.get("RTZ_LIVE_LEAN_ALL") == "1"
        with tempfile.TemporaryDirectory(prefix="rtz_live_lean_c_") as td:
            tmp_open = _make_merged_open_races(Path(td))
            jobs: list[tuple[str, str, str, Path, int | None]] = []
            for entry in staged:
                rid = entry["race_id"]
                pkg = REPO_ROOT / "challenges" / rid / "v1"
                cases_to_check = entry["cases"] if verify_all else entry["cases"][:1]
                for c in cases_to_check:
                    cid = c["case_id"]
                    jobs.append((rid, cid, "baseline", pkg / "baselines" / f"baseline_{cid}.sbean", int(c["baseline_cost"])))
                    jobs.append((rid, cid, "reference", pkg / "examples" / f"reference_{cid}.sbean", int(c["reference_cost"])))
                jobs.append((rid, entry["cases"][0]["case_id"], "invalid", pkg / "tests" / "invalid_case1.sbean", None))

            def _run(job: tuple[str, str, str, Path, int | None]) -> tuple[str, str, str, int | None, dict]:
                rid, cid, role, p, exp_cost = job
                rec = verify_sbean_bytes(p.read_bytes(), timeout_seconds=120, open_races_path=tmp_open)
                return rid, cid, role, exp_cost, rec

            inner_workers = max(1, int(os.environ.get("RTZ_TEST_INNER_WORKERS", "4")))
            with concurrent.futures.ThreadPoolExecutor(max_workers=inner_workers) as ex:
                results = list(ex.map(_run, jobs))

            self.assertEqual(len(results), 98 if verify_all else 42)
            for rid, cid, role, exp_cost, rec in results:
                axioms = set(rec.get("axioms") or [])
                self.assertTrue(axioms.issubset(ALLOWED_AXIOMS), f"{cid} {role}: forbidden axioms {axioms}")
                self.assertIn("4.14.0", str(rec.get("lean_version") or ""), f"{cid} {role}: missing Lean 4.14.0")
                if role in ("baseline", "reference"):
                    self.assertTrue(rec.get("accepted"), f"{cid} {role} rejected by Lean: {rec}")
                    self.assertEqual(rec.get("cost"), exp_cost, f"{cid} {role} cost mismatch")
                else:
                    self.assertFalse(rec.get("accepted"), f"{cid} invalid fixture unexpectedly accepted: {rec}")
                    self.assertEqual(
                        rec.get("rejection_category"),
                        "mathematically_incorrect",
                        f"{cid} invalid fixture wrong rejection category: {rec}",
                    )


if __name__ == "__main__":
    unittest.main()
