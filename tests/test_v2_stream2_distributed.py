# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end verification tests for V2 Stream 2: Distributed Pretraining Parallelism
& Non-Commutative Scans (4 Tier-S Lean 4.14.0 checker families, 12 races ML192-ML203, 36 cases).

Covers:
  1. Catalogue & package integrity across ML192-ML203 (cases.json, baseline.sbean,
     reference.sbean, baselines/, examples/, manifest.json, README.md, provenance).
  2. Strict non-duplication (zero duplicate race IDs, case IDs, or spec fingerprints)
     and strict `reference_cost < baseline_cost` across ALL 36 cases.
  3. Safe Bean v2 parse + canonicalize + IR round-trip across ALL 72 .sbean artifacts.
  4. Real Lean 4.14.0 positive replay (`checkers.replay.verify_sbean_bytes`) of baseline
     and reference across all 12 races / 4 families (`accepted=True`, `ref < base`,
     standard axioms only).
  5. Real Lean 4.14.0 negative tamper rejection across all 4 families (multiple
     distinct invariant violations per family).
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
STREAM2_ENTRIES_PATH = CHALLENGES_DIR / "v2_stream2_distributed_entries.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_RACES = [f"ML{i}" for i in range(192, 204)]

EXPECTED_FAMILY_COUNTS: dict[str, tuple[int, int]] = {
    "MoEExpertPlacementRouting": (3, 9),
    "MeshShardingSynthesis": (3, 9),
    "NonCommPrefixCircuit": (3, 9),
    "BuddyRingAttentionBalance": (3, 9),
}

EXPECTED_THEOREMS: dict[str, str] = {
    "MoEExpertPlacementRouting": "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
    "MeshShardingSynthesis": "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
    "NonCommPrefixCircuit": "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
    "BuddyRingAttentionBalance": "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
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


class TestV2Stream2Catalogue(unittest.TestCase):
    """Pure-Python catalogue, package structure, non-duplication, headroom, and .sbean round-trip."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.entries = json.loads(STREAM2_ENTRIES_PATH.read_text(encoding="utf-8"))
        cls.open_races = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))

    def test_stream2_counts_and_4_family_distribution(self) -> None:
        races = self.entries["races"]
        self.assertEqual(len(races), 12)
        self.assertEqual(self.entries["race_count"], 12)
        self.assertEqual(self.entries["case_count"], 36)
        self.assertEqual([r["race_id"] for r in races], EXPECTED_RACES)

        fam_races: dict[str, int] = {}
        fam_cases: dict[str, int] = {}
        for r in races:
            f = r["checker_family"]
            fam_races[f] = fam_races.get(f, 0) + 1
            fam_cases[f] = fam_cases.get(f, 0) + len(r["cases"])
            self.assertEqual(r["lean_theorem"], EXPECTED_THEOREMS[f])
            self.assertIn(r["contract_classification"], {
                "complete_problem",
                "mathematical_subproblem",
                "scheduling_abstraction",
                "microbenchmark",
                "tutorial",
            })
            self.assertTrue(str(r.get("executable_scope_note", "")).strip())
            wp = r.get("workload_provenance")
            self.assertIsInstance(wp, dict)
            self.assertEqual(wp["derivation"], "clean_room_mathematical_specification")
            self.assertEqual(wp["licence"], "Apache-2.0")
            self.assertIs(wp["proprietary_code_copied"], False)

        self.assertEqual(set(fam_races.keys()), set(EXPECTED_FAMILY_COUNTS.keys()))
        for fam, (exp_r, exp_c) in EXPECTED_FAMILY_COUNTS.items():
            self.assertEqual(fam_races[fam], exp_r, f"{fam} race count mismatch")
            self.assertEqual(fam_cases[fam], exp_c, f"{fam} case count mismatch")

    def test_open_races_contains_all_12_stream2_races(self) -> None:
        open_ids = {r["race_id"] for r in self.open_races["races"]}
        for rid in EXPECTED_RACES:
            self.assertIn(rid, open_ids)
        self.assertEqual(self.open_races["open_race_count"], len(self.open_races["races"]))
        self.assertGreaterEqual(self.open_races["open_race_count"], 311)
        for fam in EXPECTED_FAMILY_COUNTS:
            self.assertGreaterEqual(self.open_races["by_checker_family"].get(fam, 0), 3)

    def test_zero_duplicate_fingerprints_strict_headroom_and_package_files(self) -> None:
        seen_fps: dict[str, str] = {}
        seen_cases: set[str] = set()
        total_cases = 0

        for r in self.entries["races"]:
            rid = r["race_id"]
            pkg = CHALLENGES_DIR / rid / "v1"
            for req_file in ("cases.json", "baseline.sbean", "reference.sbean", "manifest.json", "README.md"):
                self.assertTrue((pkg / req_file).is_file(), f"Missing {pkg / req_file}")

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

                self.assertLess(
                    c["reference_cost"],
                    c["baseline_cost"],
                    f"Expected strict reference < baseline for {cid}",
                )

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
        self.assertEqual(total_cases, 36)


class TestV2Stream2LeanReplay(unittest.TestCase):
    """Real Lean 4.14.0 positive replay and negative tamper rejection across all 4 families."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_ready = _has_lean()
        if not cls.lean_ready and os.environ.get("RTZ_REQUIRE_LEAN") == "1":
            raise RuntimeError("RTZ_REQUIRE_LEAN=1 but Lean 4.14.0 lake binary is unavailable.")
        cls.entries = json.loads(STREAM2_ENTRIES_PATH.read_text(encoding="utf-8"))

    def _require_lean(self) -> None:
        if not self.lean_ready:
            self.skipTest("Lean 4.14.0 toolchain not available on PATH")

    def _verify(self, raw: bytes) -> dict:
        return rtz_replay.verify_sbean_bytes(
            raw, require_hard_isolation=False, require_cgroup_limits=False
        )

    def _assert_rejected_by_lean(self, raw: bytes, msg: str) -> None:
        rec = self._verify(raw)
        self.assertFalse(rec["accepted"], msg)
        self.assertNotEqual(
            rec.get("rejection_category"),
            "invalid_syntax",
            f"Expected semantic Lean rejection, got syntax error: {rec}",
        )
        self.assertNotIn("Lean replay failed", str(rec.get("error") or ""), f"Lean crashed instead of rejecting: {rec}")

    def _assert_positive_case(self, race: dict, case: dict) -> None:
        rid = race["race_id"]
        cid = case["case_id"]
        fam = race["checker_family"]
        pkg = CHALLENGES_DIR / rid / "v1"

        base_bytes = (pkg / "baselines" / f"baseline_{cid}.sbean").read_bytes()
        ref_bytes = (pkg / "examples" / f"reference_{cid}.sbean").read_bytes()

        r_base = self._verify(base_bytes)
        self.assertTrue(r_base["accepted"], f"{cid} baseline rejected: {r_base}")
        self.assertEqual(r_base["theorem"], EXPECTED_THEOREMS[fam])
        self.assertTrue(set(r_base["axioms"]).issubset(ALLOWED_AXIOMS))
        self.assertEqual(r_base["cost"], case["baseline_cost"])

        r_ref = self._verify(ref_bytes)
        self.assertTrue(r_ref["accepted"], f"{cid} reference rejected: {r_ref}")
        self.assertEqual(r_ref["theorem"], EXPECTED_THEOREMS[fam])
        self.assertTrue(set(r_ref["axioms"]).issubset(ALLOWED_AXIOMS))
        self.assertEqual(r_ref["cost"], case["reference_cost"])

        self.assertLess(r_ref["cost"], r_base["cost"], f"{cid} reference must strictly beat baseline")

    def test_positive_lean_replay_all_12_races_and_scaling_cases(self) -> None:
        self._require_lean()
        # Replay case-1 of ALL 12 races plus the largest frontier case (-3) of one race per family
        frontier_check_races = {"ML192", "ML197", "ML199", "ML203"}
        for race in self.entries["races"]:
            with self.subTest(race=race["race_id"], case=race["cases"][0]["case_id"]):
                self._assert_positive_case(race, race["cases"][0])
            if race["race_id"] in frontier_check_races:
                with self.subTest(race=race["race_id"], case=race["cases"][2]["case_id"]):
                    self._assert_positive_case(race, race["cases"][2])

    def test_negative_tamper_moe_expert_placement_routing(self) -> None:
        self._require_lean()
        ref_path = CHALLENGES_DIR / "ML192" / "v1" / "examples" / "reference_ML192-1.sbean"
        txt = ref_path.read_text(encoding="utf-8")

        # 1a. Dropped tokens: reduce first route's token count by 1 -> violates zero-drop conservation
        bad_drop = re.sub(
            r"tokens: (\d+)\);",
            lambda m: f"tokens: {max(1, int(m.group(1)) - 1)});",
            txt,
            count=1,
        )
        self.assertNotEqual(bad_drop, txt)
        self._assert_rejected_by_lean(bad_drop.encode("utf-8"), "Dropped tokens in MoEExpertPlacementRouting must be rejected")

        # 1b. Route to an unplaced expert replica: remove first place(e, g) that has an active route
        m_rt = re.search(r"route\(u: (\d+), g: (\d+), e: (\d+), tokens: (\d+)\);", txt)
        self.assertIsNotNone(m_rt)
        assert m_rt is not None
        g_used, e_used = int(m_rt.group(2)), int(m_rt.group(3))
        bad_unplaced = txt.replace(f"    place(e: {e_used}, g: {g_used});\n", "", 1)
        self.assertNotEqual(bad_unplaced, txt)
        self._assert_rejected_by_lean(bad_unplaced.encode("utf-8"), "Routing to unplaced replica in MoEExpertPlacementRouting must be rejected")

        # 1c. Per-replica capacity cap violation on ML193-1: route all tokens of hot expert 0 to one replica
        ml193_cases = json.loads((CHALLENGES_DIR / "ML193" / "v1" / "cases.json").read_text(encoding="utf-8"))
        spec193 = ml193_cases["cases"][0]["spec_data"]
        ref193 = (CHALLENGES_DIR / "ML193" / "v1" / "examples" / "reference_ML193-1.sbean").read_text(encoding="utf-8")
        # Redirect every route for expert 0 to the first GPU hosting expert 0
        m_p0 = re.search(r"place\(e: 0, g: (\d+)\);", ref193)
        self.assertIsNotNone(m_p0)
        assert m_p0 is not None
        g0 = int(m_p0.group(1))
        bad_cap = re.sub(r"route\(u: (\d+), g: \d+, e: 0, tokens: (\d+)\);", rf"route(u: \1, g: {g0}, e: 0, tokens: \2);", ref193)
        self.assertNotEqual(bad_cap, ref193)
        # Verify expert 0 total demand exceeds rep_cap
        tot_e0 = sum(d["tokens"] for d in spec193["demands"] if d["e"] == 0)
        self.assertGreater(tot_e0, spec193["rep_cap"])
        self._assert_rejected_by_lean(bad_cap.encode("utf-8"), "Exceeded rep_cap in MoEExpertPlacementRouting must be rejected")

    def test_negative_tamper_mesh_sharding_synthesis(self) -> None:
        self._require_lean()
        ref_path = CHALLENGES_DIR / "ML195" / "v1" / "examples" / "reference_ML195-1.sbean"
        txt = ref_path.read_text(encoding="utf-8")
        m_as = re.search(r"assign \[([^\]]+)\];", txt)
        self.assertIsNotNone(m_as)
        assert m_as is not None
        vals = [int(x.strip()) for x in m_as.group(1).split(",")]

        # 2a. Memory-cap OOM violation: set all non-fixed interior nodes to strategy 0 (unsharded Replicate)
        oom_vals = [vals[0]] + [0] * (len(vals) - 2) + [vals[-1]]
        bad_oom = txt[: m_as.start()] + f"assign [{', '.join(str(v) for v in oom_vals)}];" + txt[m_as.end() :]
        self._assert_rejected_by_lean(bad_oom.encode("utf-8"), "Memory-cap OOM in MeshShardingSynthesis must be rejected")

        # 2b. Invalid out-of-range strategy index (99 >= |S_v|)
        oob_vals = list(vals)
        oob_vals[1] = 99
        bad_oob = txt[: m_as.start()] + f"assign [{', '.join(str(v) for v in oob_vals)}];" + txt[m_as.end() :]
        self._assert_rejected_by_lean(bad_oob.encode("utf-8"), "Out-of-range strategy index in MeshShardingSynthesis must be rejected")

        # 2c. Fixed boundary constraint violation (flip fixed node 0)
        fix_vals = list(vals)
        fix_vals[0] = 0 if vals[0] != 0 else 1
        bad_fix = txt[: m_as.start()] + f"assign [{', '.join(str(v) for v in fix_vals)}];" + txt[m_as.end() :]
        self._assert_rejected_by_lean(bad_fix.encode("utf-8"), "Fixed boundary violation in MeshShardingSynthesis must be rejected")

    def test_negative_tamper_noncomm_prefix_circuit(self) -> None:
        self._require_lean()
        ref_path = CHALLENGES_DIR / "ML198" / "v1" / "examples" / "reference_ML198-1.sbean"
        txt = ref_path.read_text(encoding="utf-8")

        # 3a. Reversed non-commutative operand order: swap l and r in first combine gate!
        m_c = re.search(r"combine\(l: (\d+), r: (\d+), rank: (\d+)\);", txt)
        self.assertIsNotNone(m_c)
        assert m_c is not None
        bad_swap = (
            txt[: m_c.start()]
            + f"combine(l: {m_c.group(2)}, r: {m_c.group(1)}, rank: {m_c.group(3)});"
            + txt[m_c.end() :]
        )
        self._assert_rejected_by_lean(bad_swap.encode("utf-8"), "Swapped non-commutative operands in NonCommPrefixCircuit must be rejected")

        # 3b. Exceeded max_depth: build a depth-11 ripple chain for n=12 (max_depth < 11)
        ripple_lines = [
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML198",
            "#@spec_version 1",
            "#@case ML198-1",
            "#@parent none",
            "alg ml198_1_too_deep {",
            "  noncomm_prefix main(leaves: 12, ranks: 1) {",
            "    combine(l: 0, r: 1, rank: 0);",
        ]
        for i in range(2, 12):
            ripple_lines.append(f"    combine(l: {12 + i - 2}, r: {i}, rank: 0);")
        outs = [0] + [12 + k for k in range(11)]
        ripple_lines.append(f"    outputs [{', '.join(str(w) for w in outs)}];")
        ripple_lines.extend(["  }", "}"])
        bad_depth = "\n".join(ripple_lines) + "\n"
        self._assert_rejected_by_lean(bad_depth.encode("utf-8"), "Exceeded max_depth in NonCommPrefixCircuit must be rejected")

        # 3c. Distributed rank delivery mismatch on ML199-1: move last gate to wrong rank
        ref199 = (CHALLENGES_DIR / "ML199" / "v1" / "examples" / "reference_ML199-1.sbean").read_text(encoding="utf-8")
        matches = list(re.finditer(r"combine\(l: (\d+), r: (\d+), rank: (\d+)\);", ref199))
        self.assertTrue(matches)
        last_m = matches[-1]
        wrong_rk = (int(last_m.group(3)) + 1) % 4
        bad_rk = (
            ref199[: last_m.start()]
            + f"combine(l: {last_m.group(1)}, r: {last_m.group(2)}, rank: {wrong_rk});"
            + ref199[last_m.end() :]
        )
        self._assert_rejected_by_lean(bad_rk.encode("utf-8"), "Wrong required output rank in NonCommPrefixCircuit must be rejected")

    def test_negative_tamper_buddy_ring_attention_balance(self) -> None:
        self._require_lean()
        ref_path = CHALLENGES_DIR / "ML201" / "v1" / "examples" / "reference_ML201-1.sbean"
        txt = ref_path.read_text(encoding="utf-8")

        # 4a. Misaligned buddy group: set seq 0 to start=1, size=2 (1 % 2 != 0)
        bad_misaligned = re.sub(
            r"group\(seq: 0, start: \d+, size: \d+\);",
            "group(seq: 0, start: 1, size: 2);",
            txt,
            count=1,
        )
        self.assertNotEqual(bad_misaligned, txt)
        self._assert_rejected_by_lean(bad_misaligned.encode("utf-8"), "Misaligned buddy group in BuddyRingAttentionBalance must be rejected")

        # 4b. Violated dual linear+quadratic balance tolerance: force ALL sequences onto rank 0 (start=0, size=1)
        bad_unbal = re.sub(
            r"group\(seq: (\d+), start: \d+, size: \d+\);",
            r"group(seq: \1, start: 0, size: 1);",
            txt,
        )
        self.assertNotEqual(bad_unbal, txt)
        self._assert_rejected_by_lean(bad_unbal.encode("utf-8"), "Dual linear+quadratic imbalance in BuddyRingAttentionBalance must be rejected")

        # 4c. Non-power-of-two buddy group size (size: 3)
        bad_nonpow2 = re.sub(
            r"group\(seq: 0, start: \d+, size: \d+\);",
            "group(seq: 0, start: 0, size: 3);",
            txt,
            count=1,
        )
        self._assert_rejected_by_lean(bad_nonpow2.encode("utf-8"), "Non-power-of-two group size in BuddyRingAttentionBalance must be rejected")


if __name__ == "__main__":
    unittest.main()
