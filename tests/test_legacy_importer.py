# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive tests for Safe Bean v2 legacy importer, N03 v2 / O02 v1 .sbean migration, and v2 corpus."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.contracts import get_race_contract
from challenges.packages import validate_challenge_package
from checkers.bean.sbean import (
    SBeanError,
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    validate_sbean,
)
from tools.import_legacy_plan import (
    LegacyImportError,
    import_legacy_plan_dict,
    import_legacy_plan_file,
)

N03_V2_DIR = REPO_ROOT / "challenges" / "N03" / "v2"
O02_V1_DIR = REPO_ROOT / "challenges" / "O02" / "v1"
CORPUS_DIR = REPO_ROOT / "challenges" / "corpus" / "sbean"
REAL_PRS_DIR = Path("/data/RaceToZero/repos/submissions/tests/fixtures/real_prs")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class TestLegacyPlanImporter(unittest.TestCase):
    @unittest.skipUnless(
        (REAL_PRS_DIR / "pr1" / "plan.json").is_file()
        and (REAL_PRS_DIR / "pr2" / "plan.json").is_file(),
        "External submissions repo real_prs fixtures not present in standalone checkout",
    )
    def test_import_real_pr1_and_pr2_with_lean_replay(self) -> None:
        for pr_name, exp_case, exp_cost in (("pr1", "O02-1", 35), ("pr2", "O02-2", 102)):
            src = REAL_PRS_DIR / pr_name / "plan.json"
            orig = json.loads(src.read_text(encoding="utf-8"))
            res = import_legacy_plan_file(src, verify_lean=True)
            self.assertEqual(res.race_id, "o02-topk-v1")
            self.assertEqual(res.header_race, "O02")
            self.assertEqual(res.spec_version, 1)
            self.assertEqual(res.case_id, exp_case)
            self.assertEqual(res.parent_id, orig["parent_id"])
            self.assertEqual(res.lowered_ir["plan"]["wires"], orig["plan"]["wires"])
            self.assertEqual(res.lowered_ir["plan"]["cert_nodes"], orig["plan"]["cert_nodes"])
            self.assertTrue(res.lean_verified)
            self.assertEqual(res.lean_cost, exp_cost)
            self.assertEqual(res.lean_theorem, "RaceToZero.O02TopK.checkO02Case_sound")
            self.assertIsNotNone(res.lean_axioms)
            self.assertTrue(set(res.lean_axioms or ()).issubset(ALLOWED_AXIOMS))

            # Deterministic re-import produces byte-identical canonical .sbean & digest.
            res2 = import_legacy_plan_file(src, verify_lean=False)
            self.assertEqual(res.sbean_text, res2.sbean_text)
            self.assertEqual(res.canonical_sbean_sha256, res2.canonical_sbean_sha256)
            self.assertEqual(res.lowered_ir_sha256, res2.lowered_ir_sha256)

            # CLI round-trip writes valid .sbean v2 to disk.
            with tempfile.TemporaryDirectory() as tmp:
                out_path = Path(tmp) / f"{pr_name}.sbean"
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-m",
                        "tools.import_legacy_plan",
                        "--input",
                        str(src),
                        "--output",
                        str(out_path),
                        "--json",
                    ],
                    cwd=str(REPO_ROOT),
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)
                cli_doc = json.loads(proc.stdout)
                self.assertEqual(cli_doc["canonical_sbean_sha256"], res.canonical_sbean_sha256)
                self.assertEqual(out_path.read_text(encoding="utf-8"), res.sbean_text)

    def test_n03_v2_and_o02_v1_artifacts_match_json_tables_and_are_canonical(self) -> None:
        # Contracts require native alg only for open competitive races N03 and O02.
        self.assertEqual(get_race_contract("N03")["accepted_kinds"], ["alg"])
        self.assertEqual(get_race_contract("O02")["accepted_kinds"], ["alg"])
        o02_limits = get_race_contract("O02")["resource_limits"]
        self.assertEqual(o02_limits["max_sbean_bytes"], 65536)
        self.assertEqual(o02_limits["max_sbean_lines"], 1200)
        self.assertEqual(o02_limits["max_ast_nodes"], 8192)

        # N03 v2 baselines & examples match baseline.json / improved_candidate.json verbatim.
        n03_base = json.loads((N03_V2_DIR / "baseline.json").read_text(encoding="utf-8"))
        n03_imp = json.loads((N03_V2_DIR / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
        for cid in ("N03-1", "N03-2", "N03-3"):
            for path, expected_order in (
                (N03_V2_DIR / "baselines" / f"baseline_{cid}.sbean", n03_base["cases"][cid]["order"]),
                (N03_V2_DIR / "examples" / f"improved_{cid}.sbean", n03_imp["cases"][cid]["order"]),
            ):
                raw = path.read_text(encoding="utf-8")
                vres = validate_sbean(raw)
                self.assertTrue(vres.valid)
                canon, _ = canonicalize_sbean(raw)
                self.assertEqual(canon, raw, f"{path} is not canonical")
                lowered = lower_sbean_to_race_ir(raw)
                self.assertEqual(lowered.race_id, "n03-competitive-v2")
                self.assertEqual(lowered.case_id, cid)
                self.assertEqual(lowered.ir_dict["plan"]["order"], expected_order)

        # O02 v1 baselines & examples match baseline.json / improved_candidate.json verbatim.
        o02_base = json.loads((O02_V1_DIR / "baseline.json").read_text(encoding="utf-8"))
        o02_imp = json.loads((O02_V1_DIR / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
        for cid in ("O02-1", "O02-2", "O02-3"):
            for path, expected_entry in (
                (O02_V1_DIR / "baselines" / f"baseline_{cid}.sbean", o02_base["cases"][cid]),
                (O02_V1_DIR / "examples" / f"improved_{cid}.sbean", o02_imp["cases"][cid]),
            ):
                raw = path.read_text(encoding="utf-8")
                vres = validate_sbean(raw)
                self.assertTrue(vres.valid)
                canon, _ = canonicalize_sbean(raw)
                self.assertEqual(canon, raw, f"{path} is not canonical")
                lowered = lower_sbean_to_race_ir(raw)
                self.assertEqual(lowered.race_id, "o02-topk-v1")
                self.assertEqual(lowered.case_id, cid)
                self.assertEqual(lowered.ir_dict["plan"]["wires"], expected_entry["wires"])
                self.assertEqual(lowered.ir_dict["plan"]["cert_nodes"], expected_entry["cert_nodes"])

        # Both challenge packages validate cleanly with their core .sbean artifacts.
        for pkg_dir in (N03_V2_DIR, O02_V1_DIR):
            rep = validate_challenge_package(pkg_dir)
            self.assertTrue(rep["valid"])
            self.assertEqual(rep["activation_status"], "open")
            self.assertIn("reference.sbean", rep["core_sbeans"])
            self.assertIn("baseline.sbean", rep["core_sbeans"])

    def test_n03_and_o02_lean_replay_via_importer(self) -> None:
        res_n03 = import_legacy_plan_file(
            N03_V2_DIR / "examples" / "improved_candidate.json",
            case_id="N03-1",
            parent_id="baseline",
            verify_lean=True,
        )
        self.assertTrue(res_n03.lean_verified)
        self.assertEqual(res_n03.lean_cost, 28)
        self.assertEqual(res_n03.lean_theorem, "RaceToZero.N03Competitive.checkCase_sound")
        self.assertTrue(set(res_n03.lean_axioms or ()).issubset(ALLOWED_AXIOMS))

        res_o02 = import_legacy_plan_file(
            O02_V1_DIR / "examples" / "improved_candidate.json",
            case_id="O02-1",
            parent_id="baseline",
            verify_lean=True,
        )
        self.assertTrue(res_o02.lean_verified)
        self.assertEqual(res_o02.lean_cost, 35)
        self.assertEqual(res_o02.lean_theorem, "RaceToZero.O02TopK.checkO02Case_sound")
        self.assertTrue(set(res_o02.lean_axioms or ()).issubset(ALLOWED_AXIOMS))

    def test_negative_sbean_fixtures_and_importer_rejections(self) -> None:
        # Static rejections
        for bad_path in (
            N03_V2_DIR / "tests" / "duplicate_row.sbean",
            N03_V2_DIR / "tests" / "out_of_bounds.sbean",
            N03_V2_DIR / "tests" / "json_disguised.sbean",
            O02_V1_DIR / "tests" / "swapped_wire.sbean",
            O02_V1_DIR / "tests" / "out_of_bounds_wire.sbean",
            O02_V1_DIR / "tests" / "cyclic_cert.sbean",
            O02_V1_DIR / "tests" / "json_disguised.sbean",
        ):
            with self.subTest(bad_path=bad_path.name):
                with self.assertRaises(SBeanError):
                    validate_sbean(bad_path.read_bytes())

        # Lowering rejections with exact rejection_category
        for path, exp_cat in (
            (N03_V2_DIR / "tests" / "bad_restore.sbean", "mathematically_incorrect"),
            (N03_V2_DIR / "tests" / "wrong_length.sbean", "mathematically_incorrect"),
            (O02_V1_DIR / "tests" / "mismatched_cert.sbean", "certificate_mismatch"),
            (O02_V1_DIR / "tests" / "missing_cert_valid_net.sbean", "unsupported_proof_strategy"),
        ):
            with self.subTest(path=path.name):
                self.assertTrue(validate_sbean(path.read_bytes()).valid)
                with self.assertRaises(SBeanError) as ctx:
                    lower_sbean_to_race_ir(path.read_bytes())
                self.assertEqual(ctx.exception.rejection_category, exp_cat)

        # Importer fail-closed tests
        bad_payloads = [
            {"race_id": "unknown-race", "spec_version": 1, "plan": {"case_id": "X-1"}},
            {"race_id": "n03-competitive-v2", "spec_version": 1, "plan": {"case_id": "N03-1", "order": list(range(16))}},
            {"race_id": "n03-competitive-v2", "spec_version": 2, "parent_id": "../evil", "plan": {"case_id": "N03-1", "order": list(range(16))}},
            {"race_id": "n03-competitive-v2", "spec_version": 2, "plan": {"case_id": "N03-1", "order": [True] + list(range(1, 16))}},
            {"race_id": "n03-competitive-v2", "spec_version": 2, "plan": {"case_id": "N03-1", "order": [0] * 16}},
            {"race_id": "o02-topk-v1", "spec_version": 1, "plan": {"case_id": "O02-1", "wires": [[0, 1]], "cert_nodes": [{"kind": "extract_max", "width": 16, "k": 3}]}},
        ]
        for idx, bad in enumerate(bad_payloads):
            with self.subTest(bad_idx=idx):
                with self.assertRaises(LegacyImportError):
                    import_legacy_plan_dict(bad)

        # Duplicate JSON key in legacy file rejected fail-closed.
        with tempfile.TemporaryDirectory() as tmp:
            dup_json = Path(tmp) / "dup.json"
            dup_json.write_text('{"race_id": "n03-competitive-v2", "race_id": "n03-competitive-v2"}', encoding="utf-8")
            with self.assertRaises(LegacyImportError):
                import_legacy_plan_file(dup_json)

    def test_sbean_corpus_v1_and_v2_manifest_conformance(self) -> None:
        manifest = json.loads((CORPUS_DIR / "manifest.json").read_text(encoding="utf-8"))
        open_ids = {
            r["race_id"]
            for r in json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))["races"]
        }
        fixtures = manifest["fixtures"]
        v1 = [f for f in fixtures if f.get("sbean_version", 1) == 1]
        v2 = [f for f in fixtures if f.get("sbean_version", 1) == 2]
        self.assertEqual(len(v1), 13)
        self.assertGreaterEqual(len(v2), 12)

        for entry in fixtures:
            fpath = CORPUS_DIR / entry["file"]
            self.assertTrue(fpath.is_file(), entry["file"])
            raw = fpath.read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), entry["sha256"], entry["file"])

            if entry.get("sbean_version", 1) == 2:
                if entry["expected_static_sbean"] == "pass":
                    vres = validate_sbean(raw)
                    self.assertTrue(vres.valid, entry["file"])
                    if entry.get("expected_lowering") == "pass":
                        if entry.get("race") and entry["race"] not in open_ids and entry["race"] != "M03":
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("No trusted #@kind alg lowerer", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_stable_sort_valid.sbean":
                            # Historical pre-repair GraphDP witness; CL13 v1 now requires ComparatorNetwork.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL13 requires exactly 1 network", str(ctx.exception))
                        elif entry["file"] == "wave_a_codec_bitpack_valid.sbean":
                            # Historical pre-Milestone-2 codec fixture; O04 v1 now requires BitwiseCircuit bitdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("O04 requires exactly 1 bitdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_shortest_path_valid.sbean":
                            # Historical pre-Milestone-2 witness fixture; G02 v1 now requires TropicalCircuit tropdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("G02 requires exactly 1 tropdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_groups_valid.sbean":
                            # Historical pre-Milestone-3 groups fixture; K03 v1 now requires ArithmeticCircuit dag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("K03 requires exactly 1 dag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_codec_delta_valid.sbean":
                            # Historical pre-Milestone-3 codec fixture; O05 v1 now requires BitwiseCircuit bitdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("O05 requires exactly 1 bitdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_codec_rle_valid.sbean":
                            # Historical pre-Milestone-3 codec fixture; O06 v1 now requires BitwiseCircuit bitdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("O06 requires exactly 1 bitdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_triangle_count_valid.sbean":
                            # Historical pre-Milestone-3 witness fixture; G05 v1 now requires TropicalCircuit tropdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("G05 requires exactly 1 tropdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_mst_valid.sbean":
                            # Historical pre-Milestone-3 witness fixture; G08 v1 now requires TropicalCircuit tropdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("G08 requires exactly 1 tropdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_apsp_valid.sbean":
                            # Historical pre-Milestone-4 witness fixture; CL02 v1 now requires TropicalCircuit tropdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL02 requires exactly 1 tropdag declaration", str(ctx.exception))
                        elif entry["file"] in (
                            "wave_a_witness_bellman_ford_dist_valid.sbean",
                            "wave_a_witness_bellman_ford_neg_cycle_valid.sbean",
                        ):
                            # Historical pre-Milestone-4 witness fixture; CL03 v1 now requires TropicalCircuit tropdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL03 requires exactly 1 tropdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_max_flow_valid.sbean":
                            # Historical pre-Milestone-4 witness fixture; CL04 v1 now requires CommunicationSchedule commsched.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL04 requires exactly 1 commsched declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_bipartite_matching_valid.sbean":
                            # Historical pre-Milestone-4 witness fixture; CL05 v1 now requires BitwiseCircuit bitdag.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL05 requires exactly 1 bitdag declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_scc_valid.sbean":
                            # Historical pre-Milestone-4 witness fixture; CL06 v1 now requires PermutationCache perm + schedule.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL06 requires perm + exactly 1 schedule declaration", str(ctx.exception))
                        elif entry["file"] == "wave_a_witness_edit_distance_valid.sbean":
                            # Historical pre-Milestone-4 witness fixture; CL19 v1 now requires MemorySchedule memsched.
                            with self.assertRaises(SBeanError) as ctx:
                                lower_sbean_to_race_ir(raw)
                            self.assertIn("CL19 requires exactly 1 memsched declaration", str(ctx.exception))
                        else:
                            lres = lower_sbean_to_race_ir(raw)
                            self.assertEqual(lres.case_id, entry["case"])
                    elif entry.get("expected_lowering") == "fail":
                        with self.assertRaises(SBeanError) as ctx:
                            lower_sbean_to_race_ir(raw)
                        if entry.get("expected_rejection_category"):
                            self.assertEqual(ctx.exception.rejection_category, entry["expected_rejection_category"])
                        if entry.get("expected_error_substring"):
                            self.assertIn(entry["expected_error_substring"], str(ctx.exception))
                else:
                    with self.assertRaises(SBeanError) as ctx:
                        validate_sbean(raw)
                    if entry.get("expected_rejection_category"):
                        self.assertEqual(ctx.exception.rejection_category, entry["expected_rejection_category"])
                    if entry.get("expected_error_substring"):
                        self.assertIn(entry["expected_error_substring"], str(ctx.exception))

    def test_agent_briefs_pure_ascii_and_embedded_sbean_valid(self) -> None:
        for brief_path, exp_race in (
            (N03_V2_DIR / "agent.txt", "N03"),
            (O02_V1_DIR / "agent.txt", "O02"),
        ):
            raw_bytes = brief_path.read_bytes()
            non_ascii = [b for b in raw_bytes if not (b == 10 or 32 <= b <= 126)]
            self.assertEqual(non_ascii, [], f"{brief_path} contains non-printable/non-ASCII bytes")
            text = raw_bytes.decode("ascii")
            self.assertIn("Discover however you want. Submit in Safe Bean. Everyone can verify.", text)
            self.assertIn("https://github.com/race-to-zero/open-algorithm-agents", text)
            self.assertIn("candidate.sbean", text)
            self.assertIn("Participation is unpaid", text)

            # Extract embedded #@sbean version=2 ... } example and validate + lower it!
            m = re.search(r"(#@sbean version=2.*?\n\})\n", text, flags=re.DOTALL)
            self.assertIsNotNone(m, f"Missing embedded .sbean v2 example in {brief_path}")
            snippet = m.group(1) + "\n"
            vres = validate_sbean(snippet)
            self.assertTrue(vres.valid)
            self.assertEqual(vres.race, exp_race)
            lowered = lower_sbean_to_race_ir(snippet)
            self.assertEqual(lowered.header_race, exp_race)

    def test_local_search_scripts_emit_valid_sbean_v2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            n03_out = Path(tmp) / "n03"
            p1 = subprocess.run(
                [sys.executable, str(N03_V2_DIR / "search_n03_v2.py"), "--steps", "300", "--emit-sbean", str(n03_out)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(p1.returncode, 0, p1.stderr)
            for cid in ("N03-1", "N03-2", "N03-3"):
                f = n03_out / f"candidate_{cid}.sbean"
                self.assertTrue(f.is_file(), f"Missing {f}")
                self.assertTrue(validate_sbean(f.read_bytes()).valid)
                self.assertEqual(lower_sbean_to_race_ir(f.read_bytes()).case_id, cid)

            o02_out = Path(tmp) / "o02"
            p2 = subprocess.run(
                [sys.executable, str(O02_V1_DIR / "search_o02_v1.py"), "--emit-sbean", str(o02_out)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(p2.returncode, 0, p2.stderr)
            for cid in ("O02-1", "O02-2", "O02-3"):
                f = o02_out / f"candidate_{cid}.sbean"
                self.assertTrue(f.is_file(), f"Missing {f}")
                self.assertTrue(validate_sbean(f.read_bytes()).valid)
                self.assertEqual(lower_sbean_to_race_ir(f.read_bytes()).case_id, cid)


if __name__ == "__main__":
    unittest.main()
