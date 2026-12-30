#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for ML061/ML062 polynomial optimality certificates and pure-core Lean proof."""

from __future__ import annotations

import copy
from fractions import Fraction
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import certify_poly_optimality as cpo  # noqa: E402

BUNDLE_PATH = REPO_ROOT / "challenges" / "lower_bounds" / "ml061_ml062_poly_optimality.json"
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
LEAN_FILE = LEAN_DIR / "RaceToZero" / "Families" / "PolyApproxLowerBound.lean"
SUBMISSIONS_REPO = REPO_ROOT.parent / "open-algorithm-agents"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

EXPECTED_THEOREMS = (
    "RaceToZero.Families.PolyApproxLowerBound.bisect_poly_on_01",
    "RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound_exists_counterexample",
    "RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound_eval",
    "RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBound_sound",
    "RaceToZero.Families.PolyApproxLowerBound.checkPolyOptLowerBoundFor_sound",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_1_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_2_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_3_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_1_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_2_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_3_cert_valid",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_1_lower_bound_5",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_2_lower_bound_5",
    "RaceToZero.Families.PolyApproxLowerBound.ml061_3_lower_bound_7",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_1_lower_bound_6",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_2_lower_bound_7",
    "RaceToZero.Families.PolyApproxLowerBound.ml062_3_lower_bound_8",
)

EXPECTED_BOUNDS = {
    "ML061-1": 5,
    "ML061-2": 5,
    "ML061-3": 7,
    "ML062-1": 6,
    "ML062-2": 7,
    "ML062-3": 8,
}

_DEPENDS_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
_NO_AXIOMS_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def _strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


class PolyOptimalityLeanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bundle = json.loads(BUNDLE_PATH.read_text(encoding="utf-8"))
        cls.specs = cpo.load_case_specs()
        cls.by_case = {entry["case_id"]: entry for entry in cls.bundle["cases"]}

    def test_bundle_verifies_and_matches_frozen_specs(self) -> None:
        ok, errs = cpo.verify_bundle(self.bundle)
        self.assertTrue(ok, f"Bundle verification failed: {errs}")
        self.assertEqual(set(self.by_case.keys()), set(EXPECTED_BOUNDS.keys()))
        self.assertIn("oddOnly=true", self.bundle["scope_note"])
        self.assertIn("maxDegree=9", self.bundle["scope_note"])
        self.assertIn("sequential", self.bundle["scope_note"])
        self.assertIn("does NOT cover", self.bundle["scope_note"])
        for cid, exp_lb in EXPECTED_BOUNDS.items():
            entry = self.by_case[cid]
            self.assertEqual(entry["lower_bound"], exp_lb)
            self.assertEqual(entry["incumbent_cost"], exp_lb)
            self.assertTrue(entry["lower_bound_equals_incumbent"])
            self.assertEqual(entry["classification"], "PROVEN_OPTIMAL")
            cert = entry["certificate"]
            r_b = Fraction(cert["r_bounds"][cert["cheaper_budget"]], cert["r_scale"])
            target = Fraction(cert["eps_den"] - cert["eps_num"], cert["eps_den"] + cert["eps_num"])
            self.assertLess(r_b, target, f"{cid}: R(B)={r_b} not < target={target}")

    def test_ml061_3_narrow_margin_exact(self) -> None:
        entry = self.by_case["ML061-3"]
        spec_entry = self.specs["ML061-3"]
        cert = entry["certificate"]
        r6 = Fraction(cert["r_bounds"][6], cert["r_scale"])
        target = Fraction(9, 11)
        min_eps = (Fraction(1) - r6) / (Fraction(1) + r6)
        self.assertLess(r6, target)
        self.assertGreater(min_eps, Fraction(1, 10))
        # Narrow margin is strictly positive and < 0.002.
        margin = min_eps - Fraction(1, 10)
        self.assertGreater(margin, Fraction(0))
        self.assertLess(margin, Fraction(2, 1000))
        # Raising r_bounds[6] past 9/11 must fail verification.
        bad = copy.deepcopy(cert)
        bad["r_bounds"][6] = 818182
        ok, msg = cpo.verify_certificate(spec_entry, bad)
        self.assertFalse(ok)
        self.assertIn("strictly beat", msg)

    def test_incumbent_sbeans_verify(self) -> None:
        if not (SUBMISSIONS_REPO / ".git").exists():
            self.skipTest("open-algorithm-agents checkout not present")
        for cm in cpo.CASE_INCUMBENTS:
            info = cpo.verify_incumbent_submission(cm, self.specs[cm["case_id"]], SUBMISSIONS_REPO)
            self.assertTrue(info["verified"])
            self.assertEqual(info["verified_cost"], EXPECTED_BOUNDS[cm["case_id"]])
            recorded = self.by_case[cm["case_id"]]["incumbent"]
            self.assertEqual(info["candidate_sha256"], recorded["candidate_sha256"])

    def test_negative_tampered_certificates(self) -> None:
        spec_entry = self.specs["ML061-1"]
        base = self.by_case["ML061-1"]["certificate"]

        # 1. Bad node weight breaks exact annihilation.
        bad_weight = copy.deepcopy(base)
        bad_weight["transitions"][0]["weights"][0] = str(
            int(bad_weight["transitions"][0]["weights"][0]) + 1
        )
        ok, _ = cpo.verify_certificate(spec_entry, bad_weight)
        self.assertFalse(ok)

        # 2. All-zero weights rejected.
        zero_weight = copy.deepcopy(base)
        zero_weight["transitions"][0]["weights"] = ["0"] * len(zero_weight["transitions"][0]["weights"])
        ok, _ = cpo.verify_certificate(spec_entry, zero_weight)
        self.assertFalse(ok)

        # 3. Out-of-range first node (< r_bounds[b-k]) rejected.
        oob_lo = copy.deepcopy(base)
        oob_lo["transitions"][0]["node_nums"][0] -= 1
        ok, _ = cpo.verify_certificate(spec_entry, oob_lo)
        self.assertFalse(ok)

        # 4. Out-of-range last node (> x_scale) rejected.
        oob_hi = copy.deepcopy(base)
        oob_hi["transitions"][0]["node_nums"][-1] = oob_hi["transitions"][0]["x_scale"] + 1
        ok, _ = cpo.verify_certificate(spec_entry, oob_hi)
        self.assertFalse(ok)

        # 5. Duplicate / non-increasing nodes rejected.
        dup_node = copy.deepcopy(base)
        dup_node["transitions"][0]["node_nums"][1] = dup_node["transitions"][0]["node_nums"][0]
        ok, _ = cpo.verify_certificate(spec_entry, dup_node)
        self.assertFalse(ok)

        # 6. Wrong budget / mismatched r_bounds length rejected.
        bad_budget = copy.deepcopy(base)
        bad_budget["cheaper_budget"] += 1
        ok, _ = cpo.verify_certificate(spec_entry, bad_budget)
        self.assertFalse(ok)

        # 7. Missing degree partition (drop step_cost=4 transition at budget=4) rejected.
        missing_k = copy.deepcopy(base)
        missing_k["transitions"] = [
            tr for tr in missing_k["transitions"] if not (tr["budget"] == 4 and tr["step_cost"] == 4)
        ]
        ok, msg = cpo.verify_certificate(spec_entry, missing_k)
        self.assertFalse(ok)
        self.assertIn("missing transition", msg)

        # 8. Understated r_bounds[2] rejected.
        bad_rb = copy.deepcopy(base)
        bad_rb["r_bounds"][2] -= 1
        ok, _ = cpo.verify_certificate(spec_entry, bad_rb)
        self.assertFalse(ok)

        # 9. Wrong spec bindings rejected.
        for key, value in (
            ("race_id", "ML062"),
            ("case_id", "ML061-2"),
            ("spec_version", 2),
            ("domain_lo", 2499),
            ("domain_hi", 9999),
            ("eps_num", 2),
            ("eps_den", 21),
            ("odd_only", False),
            ("max_degree", 11),
            ("target_scale", 2),
            ("target_coeffs", [0, 1]),
        ):
            bad_spec = copy.deepcopy(base)
            bad_spec[key] = value
            ok, _ = cpo.verify_certificate(spec_entry, bad_spec)
            self.assertFalse(ok, f"Expected failure for tampered {key}={value!r}")

    def test_lean_source_matches_emitted_certs_and_is_pure_core(self) -> None:
        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        code_only = _strip_lean_comments(lean_src)
        for pattern in (
            r"\bimport\s+Mathlib\b",
            r"\bsorry\b",
            r"\badmit\b",
            r"\bnative_decide\b",
            r"^\s*axiom\b",
        ):
            self.assertIsNone(
                re.search(pattern, code_only, flags=re.MULTILINE),
                f"Forbidden pattern {pattern!r} found in Lean code",
            )
        emitted = cpo.emit_lean_certs(self.bundle)
        self.assertIn(emitted.strip(), lean_src)

    def test_lean_compile_and_standard_axioms_only(self) -> None:
        if shutil.which("lake") is None:
            self.skipTest("lake not installed")
        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        axiom_cmds = "\n".join(f"#print axioms {thm}" for thm in EXPECTED_THEOREMS)
        payload = lean_src + "\n\n" + axiom_cmds + "\n"
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(LEAN_DIR),
            input=payload,
            text=True,
            capture_output=True,
            timeout=180,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"lake env lean failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        combined = proc.stdout + "\n" + proc.stderr
        found: dict[str, set[str]] = {}
        for m_no in _NO_AXIOMS_RE.finditer(combined):
            found[m_no.group(1)] = set()
        for m_dep in _DEPENDS_RE.finditer(combined):
            raw_ax = m_dep.group(2).strip()
            axs = {a.strip() for a in raw_ax.split(",") if a.strip()} if raw_ax else set()
            found[m_dep.group(1)] = axs
        for thm in EXPECTED_THEOREMS:
            self.assertIn(thm, found, f"Missing #print axioms output for {thm}\nOutput:\n{combined}")
            extra = found[thm] - ALLOWED_AXIOMS
            self.assertEqual(extra, set(), f"Theorem {thm} uses disallowed axioms: {sorted(extra)}")
            bad = found[thm] & FORBIDDEN_AXIOMS
            self.assertEqual(bad, set(), f"Theorem {thm} uses forbidden axioms: {sorted(bad)}")


if __name__ == "__main__":
    unittest.main()
