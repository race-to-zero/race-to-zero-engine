# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end verification tests for the 8-structure Frontier Expansion Wave (50 races / 151 cases).

Covers:
  1. Catalogue integrity: 50 expansion races (151 cases) across 8 new mathematical
     structures, preserving all 247 pre-existing open races (= 297 total races, 892 cases).
  2. Strict non-duplication (zero duplicate race IDs, case IDs, or spec fingerprints)
     and strict `reference_cost < baseline_cost` across all 150 non-optimal cases
     (plus G4-01-4 honestly marked PROVEN_OPTIMAL).
  3. Safe Bean v2 parse + canonicalize + IR round-trip across all 302 shipped .sbean files.
  4. Real Lean 4.14.0 positive replay (`checkers.replay.verify_sbean_bytes`) on both
     baseline and reference across all 8 mathematical structures (plus G4-01 & G4-02).
  5. Real Lean 4.14.0 negative tamper rejection across all 8 mathematical structures.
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
WAVE_ENTRIES_PATH = CHALLENGES_DIR / "frontier_expansion_wave_entries.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_FAMILY_COUNTS: dict[str, tuple[int, int]] = {
    "ExactLowPrecArith": (6, 19),
    "UnbiasedEstimator": (6, 18),
    "HierarchicalMerge": (6, 18),
    "BranchingStateRecovery": (6, 18),
    "GraphDP": (8, 24),
    "BitwiseCodec": (6, 18),
    "ExactLinearCode": (6, 18),
    "PipelineMicrobatchSchedule": (6, 18),
}

EXPECTED_THEOREMS: dict[str, set[str]] = {
    "ExactLowPrecArith": {"RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound"},
    "UnbiasedEstimator": {
        "RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound",
        "RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound",
    },
    "HierarchicalMerge": {"RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound"},
    "BranchingStateRecovery": {"RaceToZero.Families.BranchingStateRecovery.checkBranchingState_sound"},
    "GraphDP": {
        "RaceToZero.Families.GraphDP.checkRoutePlan_sound",
        "RaceToZero.Families.GraphDP.checkMultiPathPlan_sound",
        "RaceToZero.Families.GraphDP.checkEditScript_sound",
    },
    "BitwiseCodec": {
        "RaceToZero.Families.BitwiseCodec.checkRleCodec_sound",
        "RaceToZero.Families.BitwiseCodec.checkBitPack_sound",
    },
    "ExactLinearCode": {"RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound"},
    "PipelineMicrobatchSchedule": {"RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound"},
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


class TestNewMathStructuresCatalogue(unittest.TestCase):
    """Pure-Python catalogue, non-duplication, headroom, and .sbean round-trip checks."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.wave = json.loads(WAVE_ENTRIES_PATH.read_text(encoding="utf-8"))
        cls.open_races = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))

    def test_wave_counts_and_8_family_distribution(self) -> None:
        races = self.wave["races"]
        self.assertEqual(len(races), 50)
        self.assertEqual(self.wave["race_count"], 50)
        self.assertEqual(self.wave["case_count"], 151)

        fam_races: dict[str, int] = {}
        fam_cases: dict[str, int] = {}
        for r in races:
            f = r["checker_family"]
            fam_races[f] = fam_races.get(f, 0) + 1
            fam_cases[f] = fam_cases.get(f, 0) + len(r["cases"])
            self.assertIn(r["contract_classification"], {
                "complete_problem",
                "mathematical_subproblem",
                "scheduling_abstraction",
                "microbenchmark",
                "tutorial",
            })
            self.assertTrue(str(r.get("executable_scope_note", "")).strip())

        self.assertEqual(set(fam_races.keys()), set(EXPECTED_FAMILY_COUNTS.keys()))
        for fam, (exp_r, exp_c) in EXPECTED_FAMILY_COUNTS.items():
            self.assertEqual(fam_races[fam], exp_r, f"{fam} race count mismatch")
            self.assertEqual(fam_cases[fam], exp_c, f"{fam} case count mismatch")

    def test_ml_frontier_10_areas_and_workload_provenance_coverage(self) -> None:
        expected_areas = {
            "long_context_attention_gqa_mla_kv",
            "sparse_moe_routing_scheduling",
            "quantised_mixed_precision",
            "backward_checkpointing_remat",
            "distributed_training_collectives",
            "ssm_associative_parallel_scans",
            "optimiser_state_compression_fusion",
            "speculative_decoding_continuous_batching",
            "tensor_networks_graph_contraction",
            "architecture_computational_redundancy",
        }
        expected_sources = {
            "FlashInfer Trace",
            "MLCommons Chakra",
            "TPU Graphs",
            "Liger Kernel",
            "KernelBench",
        }
        seen_areas: set[str] = set()
        seen_sources: set[str] = set()
        for r in self.wave["races"]:
            wp = r.get("workload_provenance")
            self.assertIsInstance(wp, dict, f"Missing workload_provenance on {r['race_id']}")
            self.assertEqual(wp["derivation"], "clean_room_mathematical_specification")
            self.assertEqual(wp["licence"], "Apache-2.0")
            self.assertIs(wp["proprietary_code_copied"], False)
            self.assertIn(wp["ml_frontier_area"], expected_areas)
            self.assertIn(wp["source_benchmark"], expected_sources)
            self.assertTrue(str(wp.get("notes", "")).strip())
            seen_areas.add(wp["ml_frontier_area"])
            seen_sources.add(wp["source_benchmark"])
            cases_doc = json.loads(
                (CHALLENGES_DIR / r["race_id"] / "v1" / "cases.json").read_text(encoding="utf-8")
            )
            self.assertEqual(cases_doc.get("workload_provenance"), wp)
        self.assertEqual(seen_areas, expected_areas, "All 10 ML Frontier areas must be covered")
        self.assertEqual(seen_sources, expected_sources, "All 5 production trace sources must be represented")

    def test_open_races_preserved_and_updated(self) -> None:
        self.assertGreaterEqual(self.open_races["open_race_count"], 299)
        self.assertEqual(self.open_races["open_race_count"], len(self.open_races["races"]))
        self.assertGreaterEqual(self.open_races["total_open_case_count"], 898)
        self.assertEqual(
            self.open_races["total_open_case_count"],
            sum(len(r["cases"]) for r in self.open_races["races"]),
        )
        self.assertGreaterEqual(len(self.open_races["by_checker_family"]), 25)
        open_ids = {r["race_id"] for r in self.open_races["races"]}
        for r in self.wave["races"]:
            self.assertIn(r["race_id"], open_ids)

    def test_zero_duplicate_fingerprints_and_strict_headroom(self) -> None:
        seen_fps: dict[str, str] = {}
        seen_cases: set[str] = set()
        total_cases = 0
        for r in self.wave["races"]:
            rid = r["race_id"]
            pkg = CHALLENGES_DIR / rid / "v1"
            ev_path = pkg / "evidence_record.json"
            self.assertTrue(ev_path.is_file(), f"Missing evidence_record.json for {rid}")
            ev = json.loads(ev_path.read_text(encoding="utf-8"))
            self.assertEqual(ev["lean_version"], "4.14.0")
            self.assertTrue(set(ev["axioms"]).issubset(ALLOWED_AXIOMS))

            for c in r["cases"]:
                cid = c["case_id"]
                total_cases += 1
                self.assertNotIn(cid, seen_cases, f"Duplicate case_id {cid}")
                seen_cases.add(cid)
                fp = _sha256_json({
                    "family": r["checker_family"],
                    "submode": r["alg_submode"],
                    "spec": c["spec_data"],
                })
                self.assertNotIn(fp, seen_fps, f"Duplicate fingerprint: {cid} == {seen_fps.get(fp)}")
                seen_fps[fp] = cid

                if cid == "G4-01-4":
                    self.assertEqual(c["headroom_status"], "PROVEN_OPTIMAL")
                    self.assertFalse(c["bot_eligible"])
                else:
                    self.assertLess(
                        c["reference_cost"],
                        c["baseline_cost"],
                        f"Expected strict reference < baseline for {cid}",
                    )

                # Verify real .sbean baseline & reference files exist and round-trip cleanly
                bp = pkg / "baselines" / f"baseline_{cid}.sbean"
                rp = pkg / "examples" / f"reference_{cid}.sbean"
                self.assertTrue(bp.is_file(), f"Missing {bp}")
                self.assertTrue(rp.is_file(), f"Missing {rp}")
                for sp in (bp, rp):
                    raw = sp.read_bytes()
                    doc = sbean.parse_sbean(raw)
                    mod = sbean.parse_sbean_alg(doc)
                    canon, _ = sbean.canonicalize_sbean(doc)
                    self.assertEqual(
                        sbean.lower_alg_module_to_ir(sbean.parse_sbean_alg(canon)),
                        sbean.lower_alg_module_to_ir(mod),
                    )
        self.assertEqual(total_cases, 151)


class TestNewMathStructuresLeanReplay(unittest.TestCase):
    """Real Lean 4.14.0 positive replay and negative tamper rejection across all 8 structures."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_ready = _has_lean()
        if not cls.lean_ready and os.environ.get("RTZ_REQUIRE_LEAN") == "1":
            raise RuntimeError("RTZ_REQUIRE_LEAN=1 but Lean 4.14.0 lake binary is unavailable.")

    def _require_lean(self) -> None:
        if not self.lean_ready:
            self.skipTest("Lean 4.14.0 toolchain not available on PATH")

    def _assert_positive_pair(self, race_id: str, case_id: str, family: str) -> None:
        pkg = CHALLENGES_DIR / race_id / "v1"
        base_bytes = (pkg / "baselines" / f"baseline_{case_id}.sbean").read_bytes()
        ref_bytes = (pkg / "examples" / f"reference_{case_id}.sbean").read_bytes()

        r_base = rtz_replay.verify_sbean_bytes(base_bytes, require_hard_isolation=False, require_cgroup_limits=False)
        self.assertTrue(r_base["accepted"], f"{case_id} baseline rejected: {r_base}")
        self.assertIn(r_base["theorem"], EXPECTED_THEOREMS[family])
        self.assertTrue(set(r_base["axioms"]).issubset(ALLOWED_AXIOMS))

        r_ref = rtz_replay.verify_sbean_bytes(ref_bytes, require_hard_isolation=False, require_cgroup_limits=False)
        self.assertTrue(r_ref["accepted"], f"{case_id} reference rejected: {r_ref}")
        self.assertIn(r_ref["theorem"], EXPECTED_THEOREMS[family])
        self.assertTrue(set(r_ref["axioms"]).issubset(ALLOWED_AXIOMS))
        self.assertLess(r_ref["cost"], r_base["cost"], f"Expected strict ref < base for {case_id}")

    def test_positive_lean_replay_all_8_families_plus_g4(self) -> None:
        self._require_lean()
        representative = [
            ("G4-01", "G4-01-1", "ExactLowPrecArith"),
            ("ML133", "ML133-1", "ExactLowPrecArith"),
            ("G4-02", "G4-02-1", "UnbiasedEstimator"),
            ("ML138", "ML138-1", "UnbiasedEstimator"),
            ("ML143", "ML143-1", "HierarchicalMerge"),
            ("ML149", "ML149-1", "BranchingStateRecovery"),
            ("ML155", "ML155-1", "GraphDP"),
            ("ML156", "ML156-1", "GraphDP"),
            ("ML157", "ML157-1", "GraphDP"),
            ("ML163", "ML163-1", "BitwiseCodec"),
            ("ML165", "ML165-1", "BitwiseCodec"),
            ("ML169", "ML169-1", "ExactLinearCode"),
            ("ML121", "ML121-1", "PipelineMicrobatchSchedule"),
        ]
        for rid, cid, fam in representative:
            with self.subTest(race=rid, case=cid, family=fam):
                self._assert_positive_pair(rid, cid, fam)

    def test_negative_tamper_rejection_all_8_families(self) -> None:
        self._require_lean()

        # 1. ExactLowPrecArith: tamper scale
        txt = (CHALLENGES_DIR / "ML133" / "v1" / "examples" / "reference_ML133-1.sbean").read_text(encoding="utf-8")
        bad = re.sub(r"scales \[([^\]]+)\];", "scales [99, 20, 5];", txt, count=1)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Tampered ExactLowPrecArith scales must be rejected")

        # 2. UnbiasedEstimator: bias an outcome weight
        txt = (CHALLENGES_DIR / "ML138" / "v1" / "examples" / "reference_ML138-1.sbean").read_text(encoding="utf-8")
        bad = txt.replace('weights=["12"', 'weights=["13"', 1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Biased UnbiasedEstimator weights must be rejected")

        # 3. HierarchicalMerge: duplicate shard leaf(0) instead of leaf(1)
        txt = (CHALLENGES_DIR / "ML143" / "v1" / "examples" / "reference_ML143-1.sbean").read_text(encoding="utf-8")
        bad = txt.replace("leaf(1)", "leaf(0)", 1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Duplicated shard in HierarchicalMerge must be rejected")

        # 4. BranchingStateRecovery: corrupt final_state
        txt = (CHALLENGES_DIR / "ML149" / "v1" / "examples" / "reference_ML149-1.sbean").read_text(encoding="utf-8")
        bad = re.sub(r"final_state (\d+);", lambda m: f"final_state {(int(m.group(1)) + 1) % 97};", txt, count=1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Corrupted final_state in BranchingStateRecovery must be rejected")

        # 5. GraphDP: drop intermediate vertex in route_plan (missing edge)
        txt = (CHALLENGES_DIR / "ML155" / "v1" / "examples" / "reference_ML155-1.sbean").read_text(encoding="utf-8")
        bad = re.sub(r"path = \[[^\]]+\];", "path = [0, 10];", txt, count=1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Invalid edge jump in GraphDP route_plan must be rejected")

        # 6. BitwiseCodec: corrupt an RLE run value
        txt = (CHALLENGES_DIR / "ML163" / "v1" / "examples" / "reference_ML163-1.sbean").read_text(encoding="utf-8")
        bad = re.sub(r"run\((-?\d+), (\d+)\);", lambda m: f"run({int(m.group(1)) + 7}, {m.group(2)});", txt, count=1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Corrupted RLE run in BitwiseCodec must be rejected")

        # 7. ExactLinearCode: swap two output wires
        txt = (CHALLENGES_DIR / "ML169" / "v1" / "examples" / "reference_ML169-1.sbean").read_text(encoding="utf-8")
        m_out = re.search(r"outputs \[([^\]]+)\];", txt)
        self.assertIsNotNone(m_out)
        assert m_out is not None
        ws = [x.strip() for x in m_out.group(1).split(",")]
        ws[0], ws[1] = ws[1], ws[0]
        bad = txt[: m_out.start()] + f"outputs [{', '.join(ws)}];" + txt[m_out.end() :]
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Swapped output wires in ExactLinearCode must be rejected")

        # 8. PipelineMicrobatchSchedule: violate F_{0,0} -> F_{0,1} precedence by setting F_{0,1} start=0
        txt = (CHALLENGES_DIR / "ML121" / "v1" / "examples" / "reference_ML121-1.sbean").read_text(encoding="utf-8")
        bad = re.sub(r"op\(m: 0, s: 1, p: F, start: \d+\);", "op(m: 0, s: 1, p: F, start: 0);", txt, count=1)
        self.assertNotEqual(bad, txt)
        rec = rtz_replay.verify_sbean_bytes(bad.encode("utf-8"), require_hard_isolation=False, require_cgroup_limits=False)
        self.assertFalse(rec["accepted"], "Precedence violation in PipelineMicrobatchSchedule must be rejected")


if __name__ == "__main__":
    unittest.main()
