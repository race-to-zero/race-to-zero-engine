#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive tests for Wave C Frontier Expansion (36 families / 108 cases)
and Verifier Capability Matrix.

Verifies:
  - >=32 families, >=96 cases, zero overlap with existing 175 open races, zero relabelling duplicates
  - package schema, pure-ASCII agent.txt, difficulty taxonomy & incumbent_provenance honesty
  - all baseline & reference .sbean pass sbean.py + replay._build_open_race_snippet
  - all invalid_case1.sbean and freshly mutated negative .sbean files are rejected
  - real Lean 4.14.0 kernel replay (standard axioms only!) across EVERY Wave C checker family,
    including ML001-3 (<3,3,3> Laderman 23), ML078-3 (<4,4,4> Strassen^2 49 OPEN_RESEARCH),
    and a negative Lean kernel rejection check
  - docs/VERIFIER_CAPABILITY_MATRIX.json & .md schema and count honesty checks
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from challenges.packages import validate_challenge_package
from checkers import replay
from checkers.bean import sbean
from tools.activate_wave_c import _build_temp_open_entry, _mutate_sbean_invalid
from tools.wave_c_frontier_generator import (
    ALLOWED_DIFFICULTIES,
    ALLOWED_INCUMBENT_PROVENANCES,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ROADMAP_PATH = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"
MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_c" / "manifest.json"
MATRIX_JSON_PATH = REPO_ROOT / "docs" / "VERIFIER_CAPABILITY_MATRIX.json"
MATRIX_MD_PATH = REPO_ROOT / "docs" / "VERIFIER_CAPABILITY_MATRIX.md"

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _lean_replay_snippet(snippet: str, timeout: int = 90) -> tuple[int, str, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(snippet)
        path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr
    finally:
        path.unlink(missing_ok=True)


def _extract_axioms(stdout: str) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout, re.DOTALL):
        ax = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
        found[m.group(1)] = ax
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", stdout):
        found[m.group(1)] = set()
    return found


class TestWaveCFrontier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        assert MANIFEST_PATH.is_file(), "Run `python3 -m tools.activate_wave_c --write` first."
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.roadmap = json.loads(ROADMAP_PATH.read_text(encoding="utf-8"))
        cls.manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        cls.rm_by_id = {f["ml_id"]: f for f in cls.roadmap["families"]}
        cls.domains = {d["domain_key"]: d["label"] for d in cls.roadmap["domains"]}
        cls.open_by_id = {r["race_id"]: r for r in cls.open_doc["races"]}

        cls.temp_dir = tempfile.TemporaryDirectory(prefix="rtz_wave_c_test_")
        cls.temp_open_path = Path(cls.temp_dir.name) / "open_races.json"
        cls.wave_c_entries: dict[str, dict] = {}
        extra_entries = []
        superseded_v1_ids: set[str] = set()
        for fam in cls.manifest["families"]:
            rid = fam["race_id"]
            if rid in cls.open_by_id and int(cls.open_by_id[rid]["spec_version"]) == 1:
                entry = cls.open_by_id[rid]
                cls.wave_c_entries[rid] = entry
            else:
                if rid in cls.open_by_id:
                    superseded_v1_ids.add(rid)
                pkg_dir = REPO_ROOT / fam["package_path"]
                cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
                pkg_meta = {**fam, "cases": cases_doc["cases"]}
                entry = _build_temp_open_entry(pkg_meta, cls.rm_by_id[rid], cls.domains)
                cls.wave_c_entries[rid] = entry
                extra_entries.append(entry)
        merged = dict(cls.open_doc)
        merged["races"] = [
            r for r in cls.open_doc["races"] if r["race_id"] not in superseded_v1_ids
        ] + extra_entries
        cls.temp_open_path.write_text(json.dumps(merged), encoding="utf-8")

    @classmethod
    def tearDownClass(cls) -> None:
        cls.temp_dir.cleanup()

    def test_counts_zero_overlap_and_no_duplicates(self) -> None:
        fams = self.manifest["families"]
        self.assertGreaterEqual(len(fams), 32)
        total_cases = sum(len(f["cases"]) for f in fams)
        self.assertGreaterEqual(total_cases, 96)
        self.assertEqual(len(fams), self.manifest["wave_c_family_count"])
        self.assertEqual(total_cases, self.manifest["wave_c_case_count"])

        wc_ids = [f["race_id"] for f in fams]
        self.assertEqual(len(wc_ids), len(set(wc_ids)))
        existing_ids = set(self.open_by_id)
        if set(wc_ids).issubset(existing_ids):
            self.assertGreaterEqual(len(existing_ids), 247)
            self.assertEqual(len(existing_ids), self.open_doc["open_race_count"])
        else:
            self.assertEqual(len(existing_ids), 175)
            self.assertEqual(set(wc_ids) & existing_ids, set())

        # No relabelling duplicate titles or identical case spec_data digests across Wave C + open races.
        spec_sigs: set[str] = set()
        for r in self.open_doc["races"]:
            if r["race_id"] in wc_ids:
                continue
            for c in r["cases"]:
                sig = json.dumps({"cf": r["checker_family"], "sd": c.get("spec_data")}, sort_keys=True)
                spec_sigs.add(sig)
        for fam in fams:
            pkg_dir = REPO_ROOT / fam["package_path"]
            cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
            self.assertEqual(len(cases_doc["cases"]), 3)
            for c in cases_doc["cases"]:
                sig = json.dumps({"cf": fam["checker_family"], "sd": c["spec_data"]}, sort_keys=True)
                self.assertNotIn(sig, spec_sigs, f"Duplicate spec_data detected for {c['case_id']}")
                spec_sigs.add(sig)

        # Ensure every roadmap ID used matches the title in roadmap.json verbatim.
        for fam in fams:
            rm = self.rm_by_id[fam["race_id"]]
            self.assertEqual(fam["title"], rm["title"])

    def test_difficulty_taxonomy_and_provenance(self) -> None:
        counts = {}
        provs = {}
        saw_open_research_lit = False
        for fam in self.manifest["families"]:
            self.assertIn(fam["difficulty"], ALLOWED_DIFFICULTIES)
            self.assertIn(fam["incumbent_provenance"], ALLOWED_INCUMBENT_PROVENANCES)
            self.assertIn(fam["contract_classification"], {"mathematical_subproblem", "scheduling_abstraction"})
            self.assertTrue(fam["executable_scope_note"])
            self.assertTrue(fam["scope_disclaimer"])
            # Scheduling abstractions must not claim real GPU latency.
            if fam["contract_classification"] == "scheduling_abstraction":
                disc = fam["scope_disclaimer"].lower()
                self.assertTrue(
                    ("does not" in disc or "excludes" in disc or "no online " in disc),
                    f"{fam['race_id']}: missing honest scope disclaimer: {fam['scope_disclaimer']!r}",
                )
            for c in fam["cases"]:
                d = c["difficulty"]
                p = c["incumbent_provenance"]
                self.assertIn(d, ALLOWED_DIFFICULTIES)
                self.assertIn(p, ALLOWED_INCUMBENT_PROVENANCES)
                counts[d] = counts.get(d, 0) + 1
                provs[p] = provs.get(p, 0) + 1
                if c["case_id"] == "ML078-3":
                    self.assertEqual(d, "OPEN_RESEARCH")
                    self.assertEqual(p, "literature_record")
                    self.assertEqual(c["baseline_cost"], 64)
                    self.assertEqual(c["reference_cost"], 49)
                    saw_open_research_lit = True
        self.assertTrue(saw_open_research_lit)
        hard_cases = sum(counts.get(k, 0) for k in ("ADVANCED", "EXPERT", "FRONTIER", "OPEN_RESEARCH"))
        total_cases = sum(counts.values())
        self.assertEqual(hard_cases, total_cases, f"All Wave C cases should be ADVANCED+, got {counts}")
        self.assertGreaterEqual(counts.get("OPEN_RESEARCH", 0), 4)
        self.assertGreaterEqual(counts.get("FRONTIER", 0), 15)
        self.assertGreaterEqual(provs.get("literature_record", 0), 1)
        self.assertGreaterEqual(provs.get("project_reference", 0), 90)

    def test_all_packages_sbean_ascii_and_negative_rejections(self) -> None:
        for fam in self.manifest["families"]:
            rid = fam["race_id"]
            pkg_dir = REPO_ROOT / fam["package_path"]
            validate_challenge_package(pkg_dir)

            agent_txt = (pkg_dir / "agent.txt").read_text(encoding="utf-8")
            self.assertTrue(agent_txt.isascii(), f"{rid}/v1/agent.txt contains non-ASCII characters")
            self.assertNotIn("\u00b1", agent_txt)
            self.assertNotIn("\u2014", agent_txt)
            self.assertNotIn("\u2013", agent_txt)

            entry = self.wave_c_entries[rid]
            for c in entry["cases"]:
                cid = c["case_id"]
                self.assertLess(c["reference_cost"], c["baseline_cost"], f"{cid}: ref >= base")
                for label, path in (
                    ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                    ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
                ):
                    raw = path.read_text(encoding="utf-8")
                    v = sbean.validate_sbean(raw, open_races_path=self.temp_open_path)
                    self.assertTrue(v.valid, f"{path}: {v.reason}")
                    low = sbean.lower_sbean_to_race_ir(raw, open_races_path=self.temp_open_path)
                    ok, cost, err, _snip, _req, _mthm = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                    self.assertTrue(ok, f"{path}: {err}")
                    self.assertEqual(cost, c[f"{label}_cost"], f"{path}: cost mismatch")

            # Check packaged invalid_case1.sbean AND freshly mutated negative .sbean are rejected.
            inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
            ref0_raw = (pkg_dir / "examples" / f"reference_{entry['cases'][0]['case_id']}.sbean").read_text(encoding="utf-8")
            mut_raw = _mutate_sbean_invalid(ref0_raw, entry["checker_family"])
            for neg_lbl, neg_raw in (("invalid_case1", inv_raw), ("mutated", mut_raw)):
                try:
                    v = sbean.validate_sbean(neg_raw, open_races_path=self.temp_open_path)
                    if v.valid:
                        low = sbean.lower_sbean_to_race_ir(neg_raw, open_races_path=self.temp_open_path)
                        ok, _, _, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertFalse(ok, f"{rid} {neg_lbl} unexpectedly accepted!")
                except (sbean.SBeanError, replay.ValidationError, ValueError, KeyError, IndexError):
                    pass

    def test_lean_kernel_replay_all_wave_c_families_and_laderman(self) -> None:
        require_lean = os.environ.get("RTZ_REQUIRE_LEAN", "1") != "0"
        if not (LEAN_DIR / ".lake").is_dir():
            if require_lean:
                self.fail("Lean .lake build directory missing while RTZ_REQUIRE_LEAN != 0.")
            self.skipTest("Lean toolchain unavailable.")

        targets: list[tuple[str, str, bool]] = [
            # (race_id, rel_sbean_path, is_open_existing)
            ("ML001", "challenges/ML001/v1/examples/reference_ML001-3.sbean", True),   # <3,3,3> Laderman 23
            ("ML078", "challenges/ML078/v1/examples/reference_ML078-3.sbean", False),  # <4,4,4> Strassen^2 49 OPEN_RESEARCH
            ("ML009", "challenges/ML009/v1/examples/reference_ML009-3.sbean", False),  # 6x6 upper-triangular sparse
            ("ML012", "challenges/ML012/v1/examples/reference_ML012-3.sbean", False),  # 2:4 structured sparse 4x4x4
            ("ML008", "challenges/ML008/v1/examples/reference_ML008-1.sbean", False),  # QuantizedLinear INT5/INT8 CSD
            ("ML035", "challenges/ML035/v1/examples/reference_ML035-1.sbean", False),  # QuantizedLinear INT2
            ("ML069", "challenges/ML069/v1/examples/reference_ML069-1.sbean", False),  # ArithmeticCircuit <=64 ops
            ("ML072", "challenges/ML072/v1/examples/reference_ML072-3.sbean", False),  # ArithmeticCircuit >64 ops chunked witness
            ("ML056", "challenges/ML056/v1/examples/reference_ML056-1.sbean", False),  # FusionRematDAG 2-layer transformer
            ("ML086", "challenges/ML086/v1/examples/reference_ML086-1.sbean", False),  # FusionRematDAG 1F1B pipeline
            ("ML032", "challenges/ML032/v1/examples/reference_ML032-1.sbean", False),  # CommunicationSchedule Ring AllGather
            ("ML082", "challenges/ML082/v1/examples/reference_ML082-1.sbean", False),  # CommunicationSchedule skewed All-to-All
            ("ML024", "challenges/ML024/v1/examples/reference_ML024-1.sbean", False),  # ExactTilingSchedule tiles
            ("ML081", "challenges/ML081/v1/examples/reference_ML081-1.sbean", False),  # ExactTilingSchedule groups
            ("ML093", "challenges/ML093/v1/examples/reference_ML093-1.sbean", False),  # PermutationCache dynamic batching
            ("ML094", "challenges/ML094/v1/examples/reference_ML094-1.sbean", False),  # PermutationCache prefix tree
        ]

        for rid, rel_path, is_existing in targets:
            with self.subTest(race_id=rid, path=rel_path):
                raw = (REPO_ROOT / rel_path).read_text(encoding="utf-8")
                op_path = OPEN_RACES_PATH if is_existing else self.temp_open_path
                entry = self.open_by_id[rid] if is_existing else self.wave_c_entries[rid]
                low = sbean.lower_sbean_to_race_ir(raw, open_races_path=op_path)
                ok, _cost, err, snippet, req_thms, _mthm = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                self.assertTrue(ok, f"{rel_path}: snippet build rejected: {err}")
                rc, stdout, stderr = _lean_replay_snippet(snippet, timeout=90)
                self.assertEqual(rc, 0, f"{rel_path}: Lean failed (rc={rc}):\n{stderr}\n{stdout}")
                axioms = _extract_axioms(stdout)
                for thm in req_thms:
                    self.assertIn(thm, axioms, f"{rel_path}: missing axioms output for {thm}:\n{stdout}")
                    extra = axioms[thm] - STANDARD_AXIOMS
                    self.assertEqual(extra, set(), f"{rel_path}: non-standard axioms on {thm}: {extra}")

        # Negative Lean kernel replay: ML078-3 missing term must prove `= false` cleanly in Lean 4.14.0.
        raw_inv = (REPO_ROOT / "challenges/ML078/v1/examples/reference_ML078-3.sbean").read_text(encoding="utf-8")
        # Remove the last term line so it parses syntactically cleanly yet fails bilinear equality.
        lines = raw_inv.splitlines()
        idx_last = max(i for i, ln in enumerate(lines) if ln.strip().startswith("term("))
        del lines[idx_last]
        raw_inv = "\n".join(lines) + "\n"
        low_inv = sbean.lower_sbean_to_race_ir(raw_inv, open_races_path=self.temp_open_path)
        ok, _cost, _err, snip_inv, req_thms, _ = replay._build_open_race_snippet(self.wave_c_entries["ML078"], low_inv.ir_dict["plan"])
        self.assertFalse(ok)
        rc, stdout, stderr = _lean_replay_snippet(snip_inv, timeout=90)
        self.assertEqual(rc, 0, f"Negative Lean replay failed to prove false: {stderr}\n{stdout}")
        self.assertIn("= false", snip_inv)
        axioms = _extract_axioms(stdout)
        for thm in req_thms:
            self.assertEqual(axioms.get(thm, set()) - STANDARD_AXIOMS, set())

    def test_verifier_capability_matrix_schema_and_honesty(self) -> None:
        self.assertTrue(MATRIX_JSON_PATH.is_file(), "Missing docs/VERIFIER_CAPABILITY_MATRIX.json")
        self.assertTrue(MATRIX_MD_PATH.is_file(), "Missing docs/VERIFIER_CAPABILITY_MATRIX.md")
        mat = json.loads(MATRIX_JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(mat["schema_version"], "rtz-verifier-capability-matrix-v1")

        live_fams = mat["live_lean_verifier_families"]
        live_names = {f["family_name"] for f in live_fams}
        expected_active_13 = set(self.open_doc["by_checker_family"].keys())
        self.assertTrue(expected_active_13.issubset(live_names))
        self.assertIn("BitwiseCodec", live_names)
        self.assertIn("GraphDP", live_names)

        required_fields = {
            "family_name",
            "status",
            "lean_module",
            "lean_theorem",
            "alg_block",
            "mathematical_semantics",
            "supported_discovery_space",
            "limitations",
            "proof_obligations",
            "verification_complexity",
            "resource_bounds",
            "current_open_race_count",
            "wave_c_staged_race_count",
        }
        sum_open = 0
        sum_wc = 0
        for f in live_fams:
            self.assertTrue(required_fields.issubset(f.keys()), f"Missing fields on {f.get('family_name')}")
            self.assertEqual(f["status"], "live_lean_4_14_0")
            self.assertEqual(
                f["current_open_race_count"],
                self.open_doc["by_checker_family"].get(f["family_name"], 0),
                f"Open race count mismatch for {f['family_name']}",
            )
            self.assertEqual(
                f["wave_c_staged_race_count"],
                self.manifest["counts_by_checker_family"].get(f["family_name"], 0),
                f"Wave C count mismatch for {f['family_name']}",
            )
            sum_open += f["current_open_race_count"]
            sum_wc += f["wave_c_staged_race_count"]
        self.assertGreaterEqual(sum_open, 247)
        self.assertEqual(sum_open, self.open_doc["open_race_count"])
        self.assertEqual(sum_wc, self.manifest["wave_c_family_count"])

        # Remaining roadmap ML families not in open 84 (32 Wave A/B + 36 Wave C + 16 Wave D) must be accounted for honestly!
        remaining_ids = set(self.rm_by_id) - set(self.open_by_id)
        self.assertEqual(len(remaining_ids), 100 - 32 - 36 - 16)
        listed_remaining = set()
        for entry in mat["remaining_ml_frontier_families"]:
            self.assertIn(entry["status"], {"needs_new_verifier", "research_draft"})
            listed_remaining.add(entry["ml_id"])
        self.assertEqual(listed_remaining, remaining_ids)

        # Planned future verifier families must be honestly marked planned_not_yet_implemented.
        self.assertGreaterEqual(len(mat["planned_verifier_capabilities"]), 10)
        for pv in mat["planned_verifier_capabilities"]:
            self.assertEqual(pv["status"], "planned_not_yet_implemented")
            self.assertTrue(pv["gap_reason"])

        md = MATRIX_MD_PATH.read_text(encoding="utf-8")
        self.assertIn("VERIFIER_CAPABILITY_MATRIX", md)
        self.assertIn("175", md)
        self.assertIn("36", md)
        self.assertIn("planned_not_yet_implemented", md)


if __name__ == "__main__":
    unittest.main()
