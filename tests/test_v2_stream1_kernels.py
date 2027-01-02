# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end verification tests for V2 Stream 1: Hardware Kernels & Compiler IR
(4 pure-core Lean 4.14.0 families, 12 ML Frontier races ML180-ML191, 36 cases).

Covers:
  1. Catalogue & package integrity: 12 races / 36 cases across 4 families,
     clean-room Apache-2.0 provenance, contract classifications, manifest.json hashes,
     zero duplicate fingerprints, and strict baseline_cost > reference_cost on all 36 cases.
  2. Safe Bean v2 parse + canonicalize + IR round-trip across all 72 shipped .sbean files.
  3. Live Lean 4.14.0 positive replay (`checkers.replay.verify_sbean_bytes`) of BOTH
     baseline and reference across ALL 4 families (every case accepted, strict headroom,
     standard axioms only).
  4. Live Lean 4.14.0 negative tamper rejection across ALL 4 families:
     - BankFreeSwizzle: singular/aliased F2 matrix AND alignment-violating matrix,
     - WarpSpecModuloSchedule: violated loop-carried dependence, exceeded warp register cap,
       AND violated variable-latency warp isolation,
     - NMChannelPermMask: non-bijective channel perm AND >N-per-M block popcount violation,
     - EGraphIRRewrite: cyclic e-graph self-loop extraction, missing child e-class, AND
       unfused peak-memory cap violation.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import unittest

from checkers.bean import sbean
from checkers import replay as rtz_replay

REPO_ROOT = Path(__file__).resolve().parent.parent
CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STREAM1_ENTRIES_PATH = CHALLENGES_DIR / "v2_stream1_kernels_entries.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_FAMILIES: dict[str, tuple[list[str], str, str]] = {
    "BankFreeSwizzle": (
        ["ML180", "ML181", "ML182"],
        "bank_free_swizzle",
        "RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound",
    ),
    "WarpSpecModuloSchedule": (
        ["ML183", "ML184", "ML185"],
        "warp_spec_modulo",
        "RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound",
    ),
    "NMChannelPermMask": (
        ["ML186", "ML187", "ML188"],
        "nm_channel_perm",
        "RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound",
    ),
    "EGraphIRRewrite": (
        ["ML189", "ML190", "ML191"],
        "egraph_extract",
        "RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound",
    ),
}


def _has_lean() -> bool:
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in os.environ.get("PATH", "") and (Path(elan_bin) / "lake").is_file():
        os.environ["PATH"] = elan_bin + ":" + os.environ.get("PATH", "")
    try:
        rtz_replay._CHECK_AXIOMS.find_lake_binary()
        return True
    except Exception:
        return False


def _sha256_json(obj: object) -> str:
    return hashlib.sha256(
        json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


class TestV2Stream1KernelsCatalogue(unittest.TestCase):
    """Catalogue integrity, non-duplication, manifest hashes, and .sbean round-trip checks."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.stream = json.loads(STREAM1_ENTRIES_PATH.read_text(encoding="utf-8"))
        cls.open_races = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))

    def test_12_races_36_cases_and_4_families(self) -> None:
        races = self.stream["races"]
        self.assertEqual(len(races), 12)
        self.assertEqual(self.stream["race_count"], 12)
        self.assertEqual(self.stream["case_count"], 36)

        by_fam: dict[str, list[str]] = {}
        for r in races:
            fam = r["checker_family"]
            by_fam.setdefault(fam, []).append(r["race_id"])
            self.assertEqual(len(r["cases"]), 3)
            self.assertIn(r["contract_classification"], {
                "complete_problem",
                "mathematical_subproblem",
                "scheduling_abstraction",
                "microbenchmark",
                "tutorial",
            })
            self.assertTrue(str(r.get("executable_scope_note", "")).strip())
            wp = r["workload_provenance"]
            self.assertEqual(wp["derivation"], "clean_room_mathematical_specification")
            self.assertEqual(wp["licence"], "Apache-2.0")
            self.assertIs(wp["proprietary_code_copied"], False)
            self.assertTrue(str(wp.get("notes", "")).strip())

        self.assertEqual(set(by_fam.keys()), set(EXPECTED_FAMILIES.keys()))
        for fam, (exp_rids, exp_blk, exp_thm) in EXPECTED_FAMILIES.items():
            self.assertEqual(sorted(by_fam[fam]), exp_rids)
            for r in races:
                if r["checker_family"] == fam:
                    self.assertEqual(r["alg_block"], exp_blk)
                    self.assertEqual(r["lean_theorem"], exp_thm)

    def test_open_races_contains_all_stream1_races(self) -> None:
        open_map = {r["race_id"]: r for r in self.open_races["races"]}
        self.assertEqual(self.open_races["open_race_count"], len(self.open_races["races"]))
        for r in self.stream["races"]:
            self.assertIn(r["race_id"], open_map)
            self.assertEqual(open_map[r["race_id"]]["checker_family"], r["checker_family"])
        for fam in EXPECTED_FAMILIES:
            self.assertGreaterEqual(self.open_races["by_checker_family"].get(fam, 0), 3)

    def test_zero_duplicate_fingerprints_strict_headroom_and_packages(self) -> None:
        seen_fps: dict[str, str] = {}
        seen_cids: set[str] = set()
        for r in self.stream["races"]:
            rid = r["race_id"]
            pkg = CHALLENGES_DIR / rid / "v1"
            for req_file in ("cases.json", "baseline.sbean", "reference.sbean", "manifest.json", "README.md"):
                self.assertTrue((pkg / req_file).is_file(), f"Missing {pkg / req_file}")

            # Verify manifest.json SHA-256 hashes match disk exactly
            manifest = json.loads((pkg / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["race_id"], rid)
            for mf in manifest["files"]:
                fp_disk = pkg / mf["path"]
                self.assertTrue(fp_disk.is_file(), f"Manifest file missing: {fp_disk}")
                raw = fp_disk.read_bytes()
                self.assertEqual(len(raw), mf["bytes"])
                self.assertEqual(hashlib.sha256(raw).hexdigest(), mf["sha256"])

            for c in r["cases"]:
                cid = c["case_id"]
                self.assertNotIn(cid, seen_cids)
                seen_cids.add(cid)
                fp = _sha256_json({
                    "family": r["checker_family"],
                    "submode": r["alg_submode"],
                    "spec": c["spec_data"],
                })
                self.assertNotIn(fp, seen_fps, f"Duplicate fingerprint: {cid} == {seen_fps.get(fp)}")
                seen_fps[fp] = cid
                self.assertLess(
                    c["reference_cost"],
                    c["baseline_cost"],
                    f"Expected strict headroom reference < baseline for {cid}",
                )

                # Round-trip parse + canonicalize + IR lower for baseline and reference .sbean
                for sp in (
                    pkg / "baselines" / f"baseline_{cid}.sbean",
                    pkg / "examples" / f"reference_{cid}.sbean",
                ):
                    self.assertTrue(sp.is_file(), f"Missing {sp}")
                    doc = sbean.parse_sbean(sp.read_bytes())
                    mod = sbean.parse_sbean_alg(doc)
                    canon, _ = sbean.canonicalize_sbean(doc)
                    self.assertEqual(
                        sbean.lower_alg_module_to_ir(sbean.parse_sbean_alg(canon)),
                        sbean.lower_alg_module_to_ir(mod),
                    )
        self.assertEqual(len(seen_cids), 36)
        self.assertEqual(len(seen_fps), 36)


class TestV2Stream1KernelsLeanReplay(unittest.TestCase):
    """Live Lean 4.14.0 positive replay and negative tamper rejection across all 4 families."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_ready = _has_lean()
        if not cls.lean_ready and os.environ.get("RTZ_REQUIRE_LEAN") == "1":
            raise RuntimeError("RTZ_REQUIRE_LEAN=1 but Lean 4.14.0 lake binary is unavailable.")
        cls.stream = json.loads(STREAM1_ENTRIES_PATH.read_text(encoding="utf-8"))

    def _require_lean(self) -> None:
        if not self.lean_ready:
            self.skipTest("Lean 4.14.0 toolchain not available on PATH")

    def _replay(self, raw: bytes) -> dict:
        return rtz_replay.verify_sbean_bytes(
            raw,
            require_hard_isolation=False,
            require_cgroup_limits=False,
        )

    def test_positive_live_lean_replay_all_36_cases(self) -> None:
        """Replay BOTH baseline and reference in live Lean 4.14.0 across all 12 races / 36 cases."""
        self._require_lean()
        for r in self.stream["races"]:
            rid = r["race_id"]
            fam = r["checker_family"]
            exp_thm = EXPECTED_FAMILIES[fam][2]
            pkg = CHALLENGES_DIR / rid / "v1"
            for c in r["cases"]:
                cid = c["case_id"]
                base_raw = (pkg / "baselines" / f"baseline_{cid}.sbean").read_bytes()
                ref_raw = (pkg / "examples" / f"reference_{cid}.sbean").read_bytes()

                r_base = self._replay(base_raw)
                self.assertTrue(r_base["accepted"], f"{cid} baseline rejected by Lean: {r_base}")
                self.assertEqual(r_base["theorem"], exp_thm)
                self.assertEqual(r_base["cost"], c["baseline_cost"])
                self.assertTrue(set(r_base["axioms"]).issubset(ALLOWED_AXIOMS))

                r_ref = self._replay(ref_raw)
                self.assertTrue(r_ref["accepted"], f"{cid} reference rejected by Lean: {r_ref}")
                self.assertEqual(r_ref["theorem"], exp_thm)
                self.assertEqual(r_ref["cost"], c["reference_cost"])
                self.assertTrue(set(r_ref["axioms"]).issubset(ALLOWED_AXIOMS))

                self.assertLess(
                    r_ref["cost"],
                    r_base["cost"],
                    f"Expected strict Lean-verified headroom on {cid}",
                )

    def test_negative_bank_free_swizzle_tampered_rejected(self) -> None:
        """Tampered BankFreeSwizzle: singular/aliased F2 matrix & alignment violation rejected by Lean."""
        self._require_lean()
        ref_txt = (CHALLENGES_DIR / "ML180" / "v1" / "examples" / "reference_ML180-1.sbean").read_text(encoding="utf-8")

        # 1. Singular (non-bijective / aliased) F2 matrix: duplicate row 1 -> [1, 1, 4, 8, 16, 32, 64]
        singular_txt = re.sub(r"rows \[[^\]]+\];", "rows [1, 1, 4, 8, 16, 32, 64];", ref_txt)
        res_sing = self._replay(singular_txt.encode("utf-8"))
        self.assertFalse(res_sing["accepted"], f"Singular F2 matrix must be rejected: {res_sing}")
        self.assertTrue(set(res_sing["axioms"]).issubset(ALLOWED_AXIOMS))

        # 2. Alignment violation (ML180-1 has align_bits=1 -> row 0 must be 1, tamper to 3 = 0b11, invertible!)
        bad_align_txt = re.sub(r"rows \[[^\]]+\];", "rows [3, 2, 4, 8, 16, 32, 64];", ref_txt)
        res_align = self._replay(bad_align_txt.encode("utf-8"))
        self.assertFalse(res_align["accepted"], f"Alignment violation must be rejected: {res_align}")
        self.assertTrue(set(res_align["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_negative_warp_spec_modulo_tampered_rejected(self) -> None:
        """Tampered WarpSpecModuloSchedule: dependence violation, reg cap, & var-latency isolation rejected by Lean."""
        self._require_lean()
        ref_txt = (CHALLENGES_DIR / "ML183" / "v1" / "examples" / "reference_ML183-1.sbean").read_text(encoding="utf-8")

        # 1. Violate loop-carried dependence by shrinking ii to 2
        bad_dep = re.sub(r"ii: \d+", "ii: 2", ref_txt)
        res_dep = self._replay(bad_dep.encode("utf-8"))
        self.assertFalse(res_dep["accepted"], f"Violated modulo dependence must be rejected: {res_dep}")
        self.assertTrue(set(res_dep["axioms"]).issubset(ALLOWED_AXIOMS))

        # 2. Violate variable-latency warp isolation & register cap by assigning all ops to warp 0
        bad_warp = re.sub(r"warp: \d+", "warp: 0", ref_txt)
        res_warp = self._replay(bad_warp.encode("utf-8"))
        self.assertFalse(res_warp["accepted"], f"Violated warp isolation/reg cap must be rejected: {res_warp}")
        self.assertTrue(set(res_warp["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_negative_nm_channel_perm_tampered_rejected(self) -> None:
        """Tampered NMChannelPermMask: non-bijective perm & >N-per-M popcount violation rejected by Lean."""
        self._require_lean()
        ref_txt = (CHALLENGES_DIR / "ML186" / "v1" / "examples" / "reference_ML186-1.sbean").read_text(encoding="utf-8")

        # 1. Non-bijective permutation (duplicate channel 0)
        bad_perm = re.sub(r"perm \[\d+,\s*\d+", "perm [0, 0", ref_txt, count=1)
        res_perm = self._replay(bad_perm.encode("utf-8"))
        self.assertFalse(res_perm["accepted"], f"Non-bijective perm must be rejected: {res_perm}")
        self.assertTrue(set(res_perm["axioms"]).issubset(ALLOWED_AXIOMS))

        # 2. Exceed N:M block sparsity (set first 4 bits of mask(0,0) to [1, 1, 1, 1] violating 2:4!)
        bad_mask = re.sub(
            r"(mask\(layer: 0, row: 0, bits: \[)[01],\s*[01],\s*[01],\s*[01]",
            r"\g<1>1, 1, 1, 1",
            ref_txt,
            count=1,
        )
        res_mask = self._replay(bad_mask.encode("utf-8"))
        self.assertFalse(res_mask["accepted"], f">N-per-M mask violation must be rejected: {res_mask}")
        self.assertTrue(set(res_mask["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_negative_egraph_ir_rewrite_tampered_rejected(self) -> None:
        """Tampered EGraphIRRewrite: cyclic self-loop, missing child, & memory-cap violation rejected by Lean."""
        self._require_lean()
        spec_189 = json.loads((CHALLENGES_DIR / "ML189" / "v1" / "cases.json").read_text(encoding="utf-8"))["cases"][0]["spec_data"]
        ref_txt = (CHALLENGES_DIR / "ML189" / "v1" / "examples" / "reference_ML189-1.sbean").read_text(encoding="utf-8")

        # Find a cyclic self-loop e-node in ML189-1 (e.g., eclass c with children == [c])
        self_loop_idx = None
        self_loop_cls = None
        for idx, nd in enumerate(spec_189["nodes"]):
            if nd["children"] == [nd["eclass"]]:
                self_loop_idx = idx
                self_loop_cls = nd["eclass"]
                break
        self.assertIsNotNone(self_loop_idx, "ML189-1 must contain a cyclic self-loop e-node")

        # 1. Cyclic extraction picking the self-loop e-node
        cyclic_txt = re.sub(
            rf"pick\(eclass: {self_loop_cls}, enode: \d+, rank: (\d+)\);",
            rf"pick(eclass: {self_loop_cls}, enode: {self_loop_idx}, rank: \1);",
            ref_txt,
        )
        self.assertNotEqual(cyclic_txt, ref_txt)
        res_cyc = self._replay(cyclic_txt.encode("utf-8"))
        self.assertFalse(res_cyc["accepted"], f"Cyclic e-graph extraction must be rejected: {res_cyc}")
        self.assertTrue(set(res_cyc["axioms"]).issubset(ALLOWED_AXIOMS))

        # 2. Unextracted child e-class (drop leaf eclass 0 pick line)
        dropped_txt = re.sub(r"\s*pick\(eclass: 0, enode: \d+, rank: \d+\);\n", "\n", ref_txt, count=1)
        self.assertNotEqual(dropped_txt, ref_txt)
        res_drop = self._replay(dropped_txt.encode("utf-8"))
        self.assertFalse(res_drop["accepted"], f"Unextracted child e-class must be rejected: {res_drop}")
        self.assertTrue(set(res_drop["axioms"]).issubset(ALLOWED_AXIOMS))

        # 3. Peak tensor memory violation in ML190-1 (pick memory-heavy unfused trap node mem_footprint=60)
        spec_190 = json.loads((CHALLENGES_DIR / "ML190" / "v1" / "cases.json").read_text(encoding="utf-8"))["cases"][0]["spec_data"]
        ref_190 = (CHALLENGES_DIR / "ML190" / "v1" / "examples" / "reference_ML190-1.sbean").read_text(encoding="utf-8")
        trap_idx = None
        trap_cls = None
        for idx, nd in enumerate(spec_190["nodes"]):
            if nd["mem_footprint"] > spec_190["mem_cap"]:
                trap_idx = idx
                trap_cls = nd["eclass"]
                break
        self.assertIsNotNone(trap_idx, "ML190-1 must contain an over-mem-cap unfused trap e-node")
        mem_bad_txt = re.sub(
            rf"pick\(eclass: {trap_cls}, enode: \d+, rank: (\d+)\);",
            rf"pick(eclass: {trap_cls}, enode: {trap_idx}, rank: \1);",
            ref_190,
        )
        res_mem = self._replay(mem_bad_txt.encode("utf-8"))
        self.assertFalse(res_mem["accepted"], f"Peak tensor memory violation must be rejected: {res_mem}")
        self.assertTrue(set(res_mem["axioms"]).issubset(ALLOWED_AXIOMS))


if __name__ == "__main__":
    unittest.main()
