# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive verification suite for Anti-Saturation Stream D (ML260-ML271, 12 races / 36 cases).

Validates:
  1. Staged open_races.json-compatible schema & metadata for ML260-ML271.
  2. Complete package file layout, valid TOML, 100% pure ASCII agent.txt,
     canonical .sbean round-trip idempotency, and evidence_record.json integrity.
  3. Zero spec-fingerprint collisions (perm_core, full, and raw sha256) against
     the entire existing challenges/open_races.json catalogue and within ML260-ML271.
  4. Strict reference_cost < baseline_cost across all 36 cases.
  5. Live Lean 4.14.0 replay via checkers.replay.verify_sbean_bytes(..., open_races_path=tmp_open)
     confirming acceptance, exact costs, clean axioms (<= {Classical.choice, Quot.sound, propext}),
     and live rejection of every race's tests/invalid_case1.sbean.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import tomllib
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay as rtz_replay
from checkers.bean import sbean
from tools.equivalence_audit import fingerprint_case

CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
STAGED_PATH = CHALLENGES_DIR / "staged_antisat_stream_d.json"

ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
ALLOWED_CLASSIFICATIONS = frozenset({
    "complete_problem",
    "mathematical_subproblem",
    "scheduling_abstraction",
    "microbenchmark",
    "tutorial",
})

EXPECTED_RACES: tuple[tuple[str, str, str, str], ...] = (
    ("ML260", "RNSAlphabetGEMM", "rns_alphabet_gemm", "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound"),
    ("ML261", "AdaptiveWeightEncoding", "adaptive_weight_enc", "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound"),
    ("ML262", "HybridRadixCacheEviction", "hybrid_radix_cache", "RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound"),
    ("ML263", "AttnFLOPBinPack", "attn_flop_binpack", "RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound"),
    ("ML264", "PrefixTreeBatchSchedule", "prefix_tree_batch", "RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound"),
    ("ML265", "GraphElimination", "graph_elim", "RaceToZero.Families.GraphElimination.checkJacobianElim_sound"),
    ("ML266", "ExactLinearCode", "linear_code", "RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound"),
    ("ML267", "HierarchicalMerge", "merge_tree", "RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound"),
    ("ML268", "BitwiseCodec", "codec", "RaceToZero.Families.BitwiseCodec.checkBitPack_sound"),
    ("ML269", "PipelineMicrobatchSchedule", "pipeline_schedule", "RaceToZero.Families.PipelineMicrobatchSchedule.checkPipelineSchedule_sound"),
    ("ML270", "MemorySchedule", "memsched", "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound"),
    ("ML271", "ExactLowPrecArith", "exact_lowprec", "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound"),
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _sha256_json(obj: object) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_pure_ascii(raw: bytes) -> bool:
    return all(b == 10 or (0x20 <= b <= 0x7E) for b in raw)


def _live_replay_job(args: tuple[str, str, str, str, str]) -> dict:
    rid, cid, kind, sbean_path_str, tmp_open_str = args
    raw_bytes = Path(sbean_path_str).read_bytes()
    rec = rtz_replay.verify_sbean_bytes(
        raw_bytes,
        timeout_seconds=120,
        require_hard_isolation=False,
        require_cgroup_limits=False,
        open_races_path=Path(tmp_open_str),
    )
    return {
        "race_id": rid,
        "case_id": cid,
        "kind": kind,
        "accepted": bool(rec.get("accepted")),
        "cost": rec.get("cost"),
        "theorem": rec.get("theorem"),
        "axioms": list(rec.get("axioms") or []),
        "error": rec.get("error"),
    }


class TestAntiSatStreamD(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.existing_races = list(cls.open_doc["races"])
        cls.staged = json.loads(STAGED_PATH.read_text(encoding="utf-8"))
        cls.staged_by_id = {r["race_id"]: r for r in cls.staged}

    def test_01_staged_manifest_and_open_races_compatibility(self) -> None:
        self.assertEqual(len(self.staged), 12)
        required_keys = {
            "race_id", "version", "spec_version", "title", "source", "domain",
            "family", "package_path", "activation_status", "lifecycle_state",
            "production_clearance", "licence", "requires_backward", "timing_only",
            "accepted_kinds", "checker_family", "lean_module", "lean_theorem",
            "alg_block", "alg_submode", "work_unit", "summary", "scope_disclaimer",
            "contract_classification", "executable_scope_note", "baseline_total_cost",
            "reference_total_cost", "cases", "headroom_status", "headroom_note",
            "bot_eligible", "assignable_case_ids",
        }
        for rid, fam, block, thm in EXPECTED_RACES:
            self.assertIn(rid, self.staged_by_id)
            entry = self.staged_by_id[rid]
            missing = required_keys - set(entry.keys())
            self.assertFalse(missing, f"{rid} missing keys: {missing}")
            self.assertEqual(entry["spec_version"], 1)
            self.assertEqual(entry["version"], "v1")
            self.assertEqual(entry["checker_family"], fam)
            self.assertEqual(entry["alg_block"], block)
            self.assertEqual(entry["lean_theorem"], thm)
            self.assertEqual(entry["licence"], "Apache-2.0")
            self.assertEqual(entry["production_clearance"], "cleared_clean_room_apache2")
            self.assertIn(entry["contract_classification"], ALLOWED_CLASSIFICATIONS)
            self.assertEqual(len(entry["cases"]), 3)
            self.assertGreater(int(entry["baseline_total_cost"]), int(entry["reference_total_cost"]))
            self.assertEqual(
                int(entry["baseline_total_cost"]),
                sum(int(c["baseline_cost"]) for c in entry["cases"]),
            )
            self.assertEqual(
                int(entry["reference_total_cost"]),
                sum(int(c["reference_cost"]) for c in entry["cases"]),
            )

    def test_02_package_files_toml_ascii_sbean_and_evidence_integrity(self) -> None:
        total_cases = 0
        for rid, fam, block, thm in EXPECTED_RACES:
            entry = self.staged_by_id[rid]
            pkg_dir = CHALLENGES_DIR / rid / "v1"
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
                self.assertTrue((pkg_dir / rel).is_file(), f"Missing {pkg_dir / rel}")

            # Valid TOML
            toml_doc = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
            self.assertEqual(toml_doc["race_id"], rid)
            self.assertEqual(toml_doc["version"], "v1")
            self.assertEqual(toml_doc["spec"]["contract_ref"], thm)

            # 100% pure ASCII agent.txt (0x20..0x7E and '\n' only)
            agent_raw = (pkg_dir / "agent.txt").read_bytes()
            self.assertTrue(_is_pure_ascii(agent_raw), f"Non-ASCII bytes in {rid}/v1/agent.txt")

            # Evidence record checks & exact SHA-256 bindings
            ev = json.loads((pkg_dir / "evidence_record.json").read_text(encoding="utf-8"))
            self.assertEqual(ev["race_id"], rid)
            self.assertTrue(ev["recorded_checks"]["baseline_executed_ok"])
            self.assertTrue(ev["recorded_checks"]["reference_executed_ok"])
            self.assertTrue(ev["recorded_checks"]["proof_replayed_ok"])
            self.assertTrue(ev["recorded_checks"]["axioms_clean"])
            lv = ev["lean_verification"]
            self.assertEqual(lv["lean_version"], "4.14.0")
            self.assertEqual(lv["theorem"], thm)
            self.assertTrue(lv["negative_fixture_rejected"])
            self.assertLessEqual(set(lv["axioms"]), ALLOWED_AXIOMS)
            self.assertEqual(
                lv["negative_sbean_sha256"],
                _sha256_file(pkg_dir / "tests" / "invalid_case1.sbean"),
            )
            ev_by_cid = {vc["case_id"]: vc for vc in lv["verified_cases"]}
            self.assertEqual(len(ev_by_cid), 3)

            for c in entry["cases"]:
                total_cases += 1
                cid = c["case_id"]
                self.assertLess(int(c["reference_cost"]), int(c["baseline_cost"]), cid)
                b_path = pkg_dir / "baselines" / f"baseline_{cid}.sbean"
                r_path = pkg_dir / "examples" / f"reference_{cid}.sbean"
                self.assertTrue(b_path.is_file(), str(b_path))
                self.assertTrue(r_path.is_file(), str(r_path))

                # Canonical sbean round-trip
                for p in (b_path, r_path):
                    raw_txt = p.read_text(encoding="utf-8")
                    f1, s1 = sbean.canonicalize_sbean(raw_txt)
                    f2, s2 = sbean.canonicalize_sbean(f1)
                    self.assertEqual(f1, f2, str(p))
                    self.assertEqual(s1, s2, str(p))

                vc = ev_by_cid[cid]
                self.assertEqual(int(vc["baseline_cost"]), int(c["baseline_cost"]))
                self.assertEqual(int(vc["reference_cost"]), int(c["reference_cost"]))
                self.assertEqual(vc["baseline_sbean_sha256"], _sha256_file(b_path))
                self.assertEqual(vc["reference_sbean_sha256"], _sha256_file(r_path))
                self.assertLessEqual(set(vc["baseline_axioms"]), ALLOWED_AXIOMS)
                self.assertLessEqual(set(vc["reference_axioms"]), ALLOWED_AXIOMS)

        self.assertEqual(total_cases, 36)

    def test_03_zero_deduplication_collisions_across_entire_catalogue(self) -> None:
        staged_ids = {str(r["race_id"]) for r in self.staged}
        seen_raw: dict[str, str] = {}
        seen_perm: dict[str, str] = {}
        seen_full: dict[str, str] = {}

        for r in self.existing_races:
            if str(r.get("race_id") or "") in staged_ids:
                continue
            cf = str(r.get("checker_family") or "")
            for c in r.get("cases") or []:
                cid = str(c.get("case_id") or "")
                seen_raw[_sha256_json({"family": cf, "spec": c.get("spec_data")})] = cid
                fp = fingerprint_case(r, c)
                seen_perm[fp["perm_core_sha256"]] = cid
                seen_full[fp["full_sha256"]] = cid

        for r in self.staged:
            cf = str(r["checker_family"])
            for c in r["cases"]:
                cid = c["case_id"]
                raw_fp = _sha256_json({"family": cf, "spec": c["spec_data"]})
                self.assertNotIn(raw_fp, seen_raw, f"{cid} collides (raw) with {seen_raw.get(raw_fp)}")
                fp = fingerprint_case(r, c)
                self.assertNotIn(fp["perm_core_sha256"], seen_perm, f"{cid} collides (perm_core) with {seen_perm.get(fp['perm_core_sha256'])}")
                self.assertNotIn(fp["full_sha256"], seen_full, f"{cid} collides (full) with {seen_full.get(fp['full_sha256'])}")
                seen_raw[raw_fp] = cid
                seen_perm[fp["perm_core_sha256"]] = cid
                seen_full[fp["full_sha256"]] = cid

    def test_04_live_lean_replay_all_12_races_and_negative_fixtures(self) -> None:
        """Live Lean 4.14.0 verification of case 1 baseline, case 1 reference, and invalid_case1
        across all 12 races (36 live Lean checks; set RTZ_LIVE_LEAN_ALL=1 for all 84)."""
        verify_all = os.environ.get("RTZ_LIVE_LEAN_ALL") == "1"
        with tempfile.TemporaryDirectory(prefix="rtz_test_antisat_d_") as td:
            tmp_open = Path(td) / "open_races.json"
            combined = json.loads(json.dumps(self.open_doc))
            new_ids = {r["race_id"] for r in self.staged}
            combined["races"] = [r for r in combined["races"] if r.get("race_id") not in new_ids] + self.staged
            tmp_open.write_text(json.dumps(combined), encoding="utf-8")

            jobs: list[tuple[str, str, str, str, str]] = []
            expected_costs: dict[tuple[str, str, str], int] = {}
            expected_thms: dict[str, str] = {}

            for rid, _, _, thm in EXPECTED_RACES:
                expected_thms[rid] = thm
                entry = self.staged_by_id[rid]
                pkg_dir = CHALLENGES_DIR / rid / "v1"
                cases_to_run = entry["cases"] if verify_all else entry["cases"][:1]
                for c in cases_to_run:
                    cid = c["case_id"]
                    jobs.append((rid, cid, "baseline", str(pkg_dir / "baselines" / f"baseline_{cid}.sbean"), str(tmp_open)))
                    jobs.append((rid, cid, "reference", str(pkg_dir / "examples" / f"reference_{cid}.sbean"), str(tmp_open)))
                    expected_costs[(rid, cid, "baseline")] = int(c["baseline_cost"])
                    expected_costs[(rid, cid, "reference")] = int(c["reference_cost"])
                c0_id = entry["cases"][0]["case_id"]
                jobs.append((rid, c0_id, "invalid", str(pkg_dir / "tests" / "invalid_case1.sbean"), str(tmp_open)))

            workers = max(1, int(os.environ.get("RTZ_TEST_INNER_WORKERS", str(min(8, max(1, os.cpu_count() or 4))))))
            with ProcessPoolExecutor(max_workers=workers) as pool:
                results = list(pool.map(_live_replay_job, jobs))

            for res in results:
                rid, cid, kind = res["race_id"], res["case_id"], res["kind"]
                if kind == "invalid":
                    self.assertFalse(res["accepted"], f"{rid} invalid_case1.sbean was unexpectedly accepted!")
                else:
                    self.assertTrue(res["accepted"], f"{rid} {cid} {kind} rejected by Lean: {res['error']}")
                    self.assertEqual(int(res["cost"]), expected_costs[(rid, cid, kind)], f"{cid} {kind} cost mismatch")
                    self.assertEqual(res["theorem"], expected_thms[rid], f"{cid} {kind} theorem mismatch")
                if res["axioms"]:
                    self.assertLessEqual(set(res["axioms"]), ALLOWED_AXIOMS, f"{cid} {kind} forbidden axioms: {res['axioms']}")


if __name__ == "__main__":
    unittest.main()
