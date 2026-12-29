# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Milestone 3 formal lower-bound & H07 v2 vertical-slice verification tests.

Verifies:
1. Full-space bilinear flattening lower bounds in pure core Lean 4.14.0
   (`H07-1 = 4`, `H07-2 = 8`, `H07-3 = 12`, `H08-1 = 6`) via `check_axioms.py`
   and exact target-polynomial identity against `cases.json`.
2. Negative soundness tests on `checkBilinearFlatteningLB` (rejects `detScale = 0`,
   corrupted right-inverse, nonzero `(Y, Y)` quadratic term, and fake rank `r+1`).
3. Full `sbean.py` -> `replay.py` (Lean 4.14.0 kernel) end-to-end verification
   of `@collab`'s `H07 v2` successor (`generate_h07_v2_successor()`): accepts
   baseline & reference across all 3 cases (`< 5s` each) and rejects tampered.
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import tempfile
import time
import unittest

from checkers import replay
from checkers.bean import sbean
from tools.challenge_generator import generate_h07_v2_successor

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _fmt_lean_int(v: int) -> str:
    return f"({v} : Int)" if v < 0 else str(v)


def _fmt_lean_poly(poly: list[list]) -> str:
    return "[" + ", ".join(
        f"([{', '.join(str(x) for x in m)}], {_fmt_lean_int(int(c))})"
        for m, c in poly
    ) + "]"


class TestLowerBoundsM3(unittest.TestCase):
    def test_axiom_check_includes_h07_and_h08_1_full_space_bounds(self) -> None:
        proc = subprocess.run(
            ["python3", "check_axioms.py"],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=f"check_axioms.py failed:\n{proc.stdout}\n{proc.stderr}")
        self.assertIn("AXIOM CHECK PASSED", proc.stdout)

        # Explicitly confirm all new theorems appear in AxiomCheck.lean
        ax_src = (LEAN_DIR / "RaceToZero" / "AxiomCheck.lean").read_text(encoding="utf-8")
        for sym in (
            "RaceToZero.Families.ArithmeticLowerBound.ker_subset_implies_span",
            "RaceToZero.Families.ArithmeticLowerBound.quad_vanish_span",
            "RaceToZero.Families.ArithmeticLowerBound.checkBilinearFlatteningLB_sound",
            "RaceToZero.Families.ArithmeticLowerBound.checkBilinearFlatteningLB_witness_sound",
            "RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound",
            "RaceToZero.LowerBoundCerts.h07_2_mul_lower_bound",
            "RaceToZero.LowerBoundCerts.h07_3_mul_lower_bound",
            "RaceToZero.LowerBoundCerts.h08_1_mul_lower_bound",
            "RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound_witness",
            "RaceToZero.LowerBoundCerts.h07_2_mul_lower_bound_witness",
            "RaceToZero.LowerBoundCerts.h07_3_mul_lower_bound_witness",
            "RaceToZero.LowerBoundCerts.h08_1_mul_lower_bound_witness",
        ):
            self.assertIn(sym, ax_src)

    def test_lean_lower_bound_targets_match_cases_json_and_reject_bad_certs(self) -> None:
        h07_cases = json.loads((REPO_ROOT / "challenges" / "H07" / "v1" / "cases.json").read_text(encoding="utf-8"))["cases"]
        h08_cases = json.loads((REPO_ROOT / "challenges" / "H08" / "v1" / "cases.json").read_text(encoding="utf-8"))["cases"]

        def _fmt_polys(polys: list) -> str:
            return "[" + ", ".join(_fmt_lean_poly(p) for p in polys) + "]"

        snippet = "\n".join([
            "import RaceToZero.LowerBoundCerts",
            "open RaceToZero.Families.ArithmeticCircuit",
            "open RaceToZero.Families.ArithmeticLowerBound",
            "open RaceToZero.LowerBoundCerts",
            # Exact target_polys equality against cases.json
            f"theorem match_h07_1 : h07_1TargetPolys = {_fmt_polys(h07_cases[0]['spec_data']['target_polys'])} := rfl",
            f"theorem match_h07_2 : h07_2TargetPolys = {_fmt_polys(h07_cases[1]['spec_data']['target_polys'])} := rfl",
            f"theorem match_h07_3 : h07_3TargetPolys = {_fmt_polys(h07_cases[2]['spec_data']['target_polys'])} := rfl",
            f"theorem match_h08_1 : h08_1TargetPolys = {_fmt_polys(h08_cases[0]['spec_data']['target_polys'])} := rfl",
            # Negative soundness checks on checkBilinearFlatteningLB
            "theorem reject_zero_det : checkBilinearFlatteningLB h07_1TargetPolys { h07_1FlatCert with detScale := 0 } 4 = false := by decide",
            "theorem reject_wrong_rank : checkBilinearFlatteningLB h07_1TargetPolys h07_1FlatCert 5 = false := by decide",
            "theorem reject_bad_inv : checkBilinearFlatteningLB h07_1TargetPolys { h07_1FlatCert with rightInv := [[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] } 4 = false := by decide",
            # Non-zero (Y, Y) quadratic term [([2, 3], 1)] MUST be rejected!
            "def badYYPolys : List Poly := [[([0, 2], 1), ([0, 5], 1), ([1, 3], 1), ([1, 4], 1), ([2, 3], 1)], [([0, 2], 1), ([0, 5], (-1 : Int)), ([1, 3], (-1 : Int)), ([1, 4], 1)]]",
            "theorem reject_nonzero_yy : checkBilinearFlatteningLB badYYPolys h07_1FlatCert 4 = false := by decide",
            "#print axioms match_h07_1",
            "#print axioms reject_nonzero_yy",
            "",
        ])
        with tempfile.TemporaryDirectory(prefix="rtz_lb_m3_") as td:
            sp = pathlib.Path(td) / "CheckLB.lean"
            sp.write_text(snippet, encoding="utf-8")
            proc = subprocess.run(
                ["lake", "env", "lean", str(sp)],
                cwd=LEAN_DIR,
                env=_lean_env(),
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f"CheckLB.lean failed:\n{proc.stdout}\n{proc.stderr}")

    def test_h07_v2_successor_end_to_end_lean_replay(self) -> None:
        pkg = generate_h07_v2_successor()
        self.assertEqual(pkg.race_id, "H07")
        self.assertEqual(pkg.spec_version, 2)
        self.assertEqual(len(pkg.cases), 3)

        with tempfile.TemporaryDirectory(prefix="rtz_h07_v2_") as td:
            open_races_path = pathlib.Path(td) / "open_races.json"
            open_races_path.write_text(
                json.dumps(
                    {
                        "schema_version": "rtz-open-races-v1",
                        "races": [
                            {
                                "race_id": pkg.race_id,
                                "slug": "h07-bilinear-v2",
                                "spec_version": pkg.spec_version,
                                "activation_status": "open",
                                "checker_family": pkg.checker_family,
                                "lean_module": pkg.lean_module,
                                "lean_theorem": pkg.lean_theorem,
                                "alg_block": pkg.alg_block,
                                "alg_submode": pkg.alg_submode,
                                "cases": [
                                    {
                                        "case_id": c.case_id,
                                        "baseline_cost": c.baseline_cost,
                                        "reference_cost": c.reference_cost,
                                        "spec_data": c.spec_data,
                                    }
                                    for c in pkg.cases
                                ],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            for case in pkg.cases:
                for label, src, expected_cost in (
                    ("baseline", case.baseline_sbean, case.baseline_cost),
                    ("reference", case.reference_sbean, case.reference_cost),
                ):
                    doc = sbean.parse_sbean(src)
                    c1, sha1 = sbean.canonicalize_sbean(doc)
                    c2, sha2 = sbean.canonicalize_sbean(sbean.parse_sbean(c1))
                    self.assertEqual(c1, c2)
                    self.assertEqual(sha1, sha2)

                    t0 = time.monotonic()
                    rec = replay.verify_sbean_bytes(
                        src.encode("utf-8"),
                        open_races_path=open_races_path,
                    )
                    dt = time.monotonic() - t0
                    self.assertTrue(
                        rec["accepted"],
                        msg=f"H07 v2 {case.case_id} {label} rejected: {rec}",
                    )
                    self.assertEqual(rec["cost"], expected_cost)
                    self.assertTrue(
                        set(rec["axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"})
                    )
                    self.assertLess(
                        dt,
                        5.0,
                        msg=f"H07 v2 {case.case_id} {label} took {dt:.2f}s (> 5s budget)",
                    )

            # Negative test: tamper output order of H07-3 reference
            ref3 = pkg.cases[2].reference_sbean
            out_idx = ref3.index("out [")
            end_idx = ref3.index("]", out_idx)
            elems = [e.strip() for e in ref3[out_idx + 5 : end_idx].split(",")]
            elems[0], elems[1] = elems[1], elems[0]
            tampered = ref3[: out_idx + 5] + ", ".join(elems) + ref3[end_idx:]
            t1 = time.monotonic()
            rec_bad = replay.verify_sbean_bytes(
                tampered.encode("utf-8"),
                open_races_path=open_races_path,
            )
            dt_bad = time.monotonic() - t1
            self.assertFalse(rec_bad["accepted"])
            self.assertIsNone(rec_bad["cost"])
            self.assertEqual(rec_bad["rejection_category"], "mathematically_incorrect")
            self.assertLess(dt_bad, 5.0)


if __name__ == "__main__":
    unittest.main()
