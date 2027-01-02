# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Live Lean 4.14.0 replay & structural tests for Stream 3:
Pretraining Numerics, Orthogonal Rotations & Structured Factorizations (ML204-ML215).

Covers all 4 strictly non-overlapping pure-core Lean 4.14.0 families:
  1. RNSAlphabetGEMM           (ML204, ML205, ML206)
  2. AdaptiveWeightEncoding    (ML207, ML208, ML209)
  3. HadamardOrthogonalCircuit (ML210, ML211, ML212)
  4. StructuredFactorCircuit   (ML213, ML214, ML215)
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay
from checkers.bean import sbean

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ENTRIES_PATH = REPO_ROOT / "challenges" / "v2_stream3_numerics_entries.json"

STREAM3_RACES: tuple[tuple[str, str, str, str], ...] = (
    ("ML204", "RNSAlphabetGEMM", "rns_alphabet_gemm", "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound"),
    ("ML205", "RNSAlphabetGEMM", "rns_alphabet_gemm", "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound"),
    ("ML206", "RNSAlphabetGEMM", "rns_alphabet_gemm", "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound"),
    ("ML207", "AdaptiveWeightEncoding", "adaptive_weight_enc", "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound"),
    ("ML208", "AdaptiveWeightEncoding", "adaptive_weight_enc", "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound"),
    ("ML209", "AdaptiveWeightEncoding", "adaptive_weight_enc", "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound"),
    ("ML210", "HadamardOrthogonalCircuit", "hadamard_orthogonal", "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound"),
    ("ML211", "HadamardOrthogonalCircuit", "hadamard_orthogonal", "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound"),
    ("ML212", "HadamardOrthogonalCircuit", "hadamard_orthogonal", "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound"),
    ("ML213", "StructuredFactorCircuit", "structured_factor", "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound"),
    ("ML214", "StructuredFactorCircuit", "structured_factor", "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound"),
    ("ML215", "StructuredFactorCircuit", "structured_factor", "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound"),
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ALLOWED_CLASSIFICATIONS = frozenset({
    "complete_problem",
    "mathematical_subproblem",
    "scheduling_abstraction",
    "microbenchmark",
    "tutorial",
})


def _replay_sbean_live(raw: str) -> dict:
    v = sbean.validate_sbean(raw, open_races_path=OPEN_RACES_PATH)
    if not v.valid:
        raise AssertionError(f"validate_sbean failed: {v.reason}")
    low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
    return replay.replay_open_race(
        low,
        require_hard_isolation=False,
        require_cgroup_limits=False,
        open_races_path=OPEN_RACES_PATH,
    )


class TestV2Stream3Numerics(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.by_id = {r["race_id"]: r for r in cls.open_doc["races"]}
        cls.entries = json.loads(ENTRIES_PATH.read_text(encoding="utf-8"))
        cls.entries_by_id = {r["race_id"]: r for r in cls.entries}

    def test_01_registry_packages_and_zero_duplicate_fingerprints(self) -> None:
        self.assertEqual(len(self.entries), 12)
        fingerprints: dict[str, str] = {}
        total_cases = 0

        for rid, family, alg_block, theorem in STREAM3_RACES:
            self.assertIn(rid, self.by_id, f"{rid} missing from open_races.json")
            self.assertIn(rid, self.entries_by_id, f"{rid} missing from v2_stream3_numerics_entries.json")
            entry = self.by_id[rid]
            self.assertEqual(entry["checker_family"], family)
            self.assertEqual(entry["alg_block"], alg_block)
            self.assertEqual(entry["lean_theorem"], theorem)
            self.assertEqual(entry["licence"], "Apache-2.0")
            self.assertEqual(entry["production_clearance"], "cleared_clean_room_apache2")
            self.assertIn(entry["contract_classification"], ALLOWED_CLASSIFICATIONS)
            self.assertTrue(entry["executable_scope_note"])
            self.assertEqual(len(entry["cases"]), 3)

            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            for req in ("cases.json", "baseline.sbean", "reference.sbean", "manifest.json", "README.md"):
                self.assertTrue((pkg_dir / req).is_file(), f"Missing {pkg_dir / req}")

            for c in entry["cases"]:
                total_cases += 1
                cid = c["case_id"]
                self.assertGreater(int(c["baseline_cost"]), int(c["reference_cost"]), cid)
                fp_raw = json.dumps(
                    {"family": family, "spec": c["spec_data"]},
                    sort_keys=True,
                    separators=(",", ":"),
                    ensure_ascii=True,
                ).encode("utf-8")
                fp = hashlib.sha256(fp_raw).hexdigest()
                self.assertNotIn(fp, fingerprints, f"Duplicate fingerprint between {cid} and {fingerprints.get(fp)}")
                fingerprints[fp] = cid

                # Validate both baseline and reference .sbean round-trip & Python semantics
                for label, path in (
                    ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                    ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
                ):
                    self.assertTrue(path.is_file(), f"Missing {path}")
                    raw = path.read_text(encoding="utf-8")
                    fmt, sha1 = sbean.canonicalize_sbean(raw)
                    fmt2, sha2 = sbean.canonicalize_sbean(fmt)
                    self.assertEqual(fmt, fmt2, str(path))
                    self.assertEqual(sha1, sha2, str(path))
                    v = sbean.validate_sbean(raw, open_races_path=OPEN_RACES_PATH)
                    self.assertTrue(v.valid, f"{path}: {v.reason}")
                    low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
                    ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                    self.assertTrue(ok, f"{path}: {err}")
                    self.assertEqual(cost, int(c[f"{label}_cost"]), str(path))

        self.assertEqual(total_cases, 36)
        self.assertEqual(len(fingerprints), 36)

    def test_02_live_lean_replay_positive_all_four_families(self) -> None:
        """Live Lean 4.14.0 kernel replay of baseline AND reference across ALL 4 families
        (plus all 12 races' primary references), asserting accepted=True, standard axioms only,
        and strict baseline_cost > reference_cost."""
        if os.environ.get("RTZ_REQUIRE_LEAN", "1") == "0":
            self.skipTest("RTZ_REQUIRE_LEAN=0")

        # 1. Baseline & reference live Lean replay on one representative race per family (all 3 cases for Case 1, plus Case 3 hardest!)
        rep_cases = [
            ("ML204", "ML204-1"),
            ("ML205", "ML205-2"),
            ("ML206", "ML206-1"),
            ("ML207", "ML207-1"),
            ("ML207", "ML207-3"),
            ("ML208", "ML208-1"),
            ("ML209", "ML209-3"),
            ("ML210", "ML210-1"),
            ("ML211", "ML211-1"),
            ("ML212", "ML212-1"),
            ("ML213", "ML213-1"),
            ("ML214", "ML214-2"),
            ("ML215", "ML215-1"),
        ]
        for rid, cid in rep_cases:
            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            base_raw = (pkg_dir / "baselines" / f"baseline_{cid}.sbean").read_text(encoding="utf-8")
            ref_raw = (pkg_dir / "examples" / f"reference_{cid}.sbean").read_text(encoding="utf-8")

            r_base = _replay_sbean_live(base_raw)
            r_ref = _replay_sbean_live(ref_raw)

            self.assertTrue(r_base["accepted"], f"{cid} baseline Lean replay rejected: {r_base}")
            self.assertTrue(r_ref["accepted"], f"{cid} reference Lean replay rejected: {r_ref}")
            self.assertIn("4.14.0", r_base["lean_version"])
            self.assertIn("4.14.0", r_ref["lean_version"])
            self.assertTrue(set(r_base["axioms"]).issubset(ALLOWED_AXIOMS), r_base["axioms"])
            self.assertTrue(set(r_ref["axioms"]).issubset(ALLOWED_AXIOMS), r_ref["axioms"])
            self.assertGreater(
                int(r_base["cost"]),
                int(r_ref["cost"]),
                f"{cid}: expected baseline {r_base['cost']} > ref {r_ref['cost']}",
            )

    def test_03_live_lean_replay_negative_rns_alphabet_gemm(self) -> None:
        """Live Lean 4.14.0 rejects non-coprime moduli, congruence mismatch, and non-alphabet entries."""
        if os.environ.get("RTZ_REQUIRE_LEAN", "1") == "0":
            self.skipTest("RTZ_REQUIRE_LEAN=0")

        ref_raw = (REPO_ROOT / "challenges" / "ML204" / "v1" / "examples" / "reference_ML204-1.sbean").read_text(encoding="utf-8")

        # (a) Tamper lam: 1 -> lam: 2 (breaks bilinear congruence)
        bad_cong = ref_raw.replace("form(lam: 1,", "form(lam: 2,", 1)
        self.assertNotEqual(bad_cong, ref_raw)
        rec = _replay_sbean_live(bad_cong)
        self.assertFalse(rec["accepted"], f"Expected congruence mismatch rejection: {rec}")
        self.assertIn("4.14.0", rec["lean_version"])

        # (b) Tamper alphabet entry -4 -> 5 (5 is NOT in FP4 E2M1 scaled-by-2!)
        bad_alpha = ref_raw.replace(", -4, -3,", ", 5, -3,", 1)
        self.assertNotEqual(bad_alpha, ref_raw)
        rec_a = _replay_sbean_live(bad_alpha)
        self.assertFalse(rec_a["accepted"], f"Expected non-alphabet entry rejection: {rec_a}")
        self.assertIn("4.14.0", rec_a["lean_version"])

        # (c) Duplicate/non-coprime modulus: replace mod(m: 9) block with another mod(m: 8) (gcd(8, 8) = 8 != 1)
        bad_coprime = re.sub(
            r"mod\(m: 9\) \{[^}]+\};",
            "mod(m: 8) {\n      form(lam: 1, group: 0, alpha: [0, 1, 2, 3, 4, -3, -2, -1], beta: [0, 1, 2, 3, 4, -3, -2, -1]);\n    };",
            ref_raw,
            count=1,
        )
        self.assertNotEqual(bad_coprime, ref_raw)
        rec_c = _replay_sbean_live(bad_coprime)
        self.assertFalse(rec_c["accepted"], f"Expected non-coprime moduli rejection: {rec_c}")
        self.assertIn("4.14.0", rec_c["lean_version"])

    def test_04_live_lean_replay_negative_adaptive_weight_encoding(self) -> None:
        """Live Lean 4.14.0 rejects AWE matrix identity mismatch, broken coverage, and non-power-of-2 denom."""
        if os.environ.get("RTZ_REQUIRE_LEAN", "1") == "0":
            self.skipTest("RTZ_REQUIRE_LEAN=0")

        ref_raw = (REPO_ROOT / "challenges" / "ML207" / "v1" / "examples" / "reference_ML207-1.sbean").read_text(encoding="utf-8")

        # (a) Matrix identity mismatch: tamper first plane's lam
        bad_mat = re.sub(r"plane\(lam: (-?\d+),", lambda m: f"plane(lam: {int(m.group(1)) + 1},", ref_raw, count=1)
        self.assertNotEqual(bad_mat, ref_raw)
        rec_m = _replay_sbean_live(bad_mat)
        self.assertFalse(rec_m["accepted"], f"Expected AWE matrix identity rejection: {rec_m}")
        self.assertIn("4.14.0", rec_m["lean_version"])

        # (b) Broken coverage: tamper first cover_a entry to [0, 0] (which encodes 0 instead of -24)
        bad_cov = re.sub(r"(cover_a \[\s*)\[[^\]]+\]", r"\1[0, 0]", ref_raw, count=1)
        self.assertNotEqual(bad_cov, ref_raw)
        rec_c = _replay_sbean_live(bad_cov)
        self.assertFalse(rec_c["accepted"], f"Expected AWE broken coverage rejection: {rec_c}")
        self.assertIn("4.14.0", rec_c["lean_version"])

        # (c) Non-power-of-2 denominator: denom: 1 -> denom: 3
        bad_den = ref_raw.replace("denom: 1,", "denom: 3,", 1)
        self.assertNotEqual(bad_den, ref_raw)
        rec_d = _replay_sbean_live(bad_den)
        self.assertFalse(rec_d["accepted"], f"Expected non-power-of-2 denom rejection: {rec_d}")
        self.assertIn("4.14.0", rec_d["lean_version"])

    def test_05_live_lean_replay_negative_hadamard_orthogonal(self) -> None:
        """Live Lean 4.14.0 rejects non-bijective permutation and non-{+1,-1} sign entry."""
        if os.environ.get("RTZ_REQUIRE_LEAN", "1") == "0":
            self.skipTest("RTZ_REQUIRE_LEAN=0")

        ref_raw = (REPO_ROOT / "challenges" / "ML210" / "v1" / "examples" / "reference_ML210-1.sbean").read_text(encoding="utf-8")

        # (a) Non-bijective permutation: duplicate first element into second position
        bad_perm = re.sub(r"perm: \[(\d+), \d+,", r"perm: [\1, \1,", ref_raw, count=1)
        self.assertNotEqual(bad_perm, ref_raw)
        rec_p = _replay_sbean_live(bad_perm)
        self.assertFalse(rec_p["accepted"], f"Expected non-bijective perm rejection: {rec_p}")
        self.assertIn("4.14.0", rec_p["lean_version"])

        # (b) Non-±1 sign entry: replace first sign with 2
        bad_sign = re.sub(r"signs: \[-?1,", "signs: [2,", ref_raw, count=1)
        self.assertNotEqual(bad_sign, ref_raw)
        rec_s = _replay_sbean_live(bad_sign)
        self.assertFalse(rec_s["accepted"], f"Expected non-+-1 sign rejection: {rec_s}")
        self.assertIn("4.14.0", rec_s["lean_version"])

    def test_06_live_lean_replay_negative_structured_factor(self) -> None:
        """Live Lean 4.14.0 rejects wrong sparse product and unsorted/duplicate factor coordinates."""
        if os.environ.get("RTZ_REQUIRE_LEAN", "1") == "0":
            self.skipTest("RTZ_REQUIRE_LEAN=0")

        ref_raw = (REPO_ROOT / "challenges" / "ML213" / "v1" / "examples" / "reference_ML213-1.sbean").read_text(encoding="utf-8")

        # (a) Wrong matrix product: flip value of entry (0, 0, 1) -> (0, 0, -1)
        bad_prod = ref_raw.replace("(0, 0, 1)", "(0, 0, -1)", 1)
        self.assertNotEqual(bad_prod, ref_raw)
        rec_p = _replay_sbean_live(bad_prod)
        self.assertFalse(rec_p["accepted"], f"Expected wrong sparse product rejection: {rec_p}")
        self.assertIn("4.14.0", rec_p["lean_version"])

        # (b) Duplicate/unsorted coordinate: replace second entry (0, 1, ...) with (0, 0, 1)
        bad_dup = re.sub(r"\(0, 1, -?\d+\)", "(0, 0, 1)", ref_raw, count=1)
        self.assertNotEqual(bad_dup, ref_raw)
        rec_d = _replay_sbean_live(bad_dup)
        self.assertFalse(rec_d["accepted"], f"Expected duplicate coord rejection: {rec_d}")
        self.assertIn("4.14.0", rec_d["lean_version"])


if __name__ == "__main__":
    unittest.main()
