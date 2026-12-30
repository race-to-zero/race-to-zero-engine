# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Focused unit tests for row-wise slice verification & exact Lean composition in BilinearTensor."""

from __future__ import annotations

import pathlib
import subprocess
import tempfile
import unittest

from checkers import replay
from checkers.bean import sbean

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _run_lean(snippet: str, timeout: int = 90) -> tuple[int, str, str]:
    with tempfile.TemporaryDirectory(prefix="rtz_bt_slice_test_") as td:
        sp = pathlib.Path(td) / "Check.lean"
        sp.write_text(snippet, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", str(sp)],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr


class TestBilinearTensorSliceReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.reg = replay._load_open_race_registry()
        cls.ml078 = cls.reg["ML078"]
        cls.ml078_3_ref = (
            REPO_ROOT / "challenges/ML078/v1/examples/reference_ML078-3.sbean"
        ).read_text(encoding="utf-8")

    def test_lean_source_has_no_sorry_or_native_decide(self) -> None:
        src = (LEAN_DIR / "RaceToZero/Families/BilinearTensor.lean").read_text(
            encoding="utf-8"
        )
        code_lines = [
            ln for ln in src.splitlines() if not ln.lstrip().startswith("--")
        ]
        # Exclude block doc-comments referencing sorry/native_decide prose
        self.assertNotIn("sorryAx", src)
        for idx, ln in enumerate(code_lines, start=1):
            stripped = ln.strip()
            if stripped.startswith(("sorry", "native_decide")) or ":= by sorry" in ln or "by native_decide" in ln:
                self.fail(f"Forbidden tactic on line {idx}: {ln}")

    def test_complete_slice_composition_and_standard_axioms(self) -> None:
        low = sbean.lower_sbean_to_race_ir(self.ml078_3_ref)
        ok, cost, err, snippet, req_thms, thm = replay._build_open_race_snippet(
            self.ml078, low.ir_dict["plan"]
        )
        self.assertTrue(ok, err)
        self.assertEqual(cost, 49)
        self.assertEqual(thm, "RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound")
        # Every single output slice c in 0..15 must have its own checkSliceFast theorem.
        for c in range(16):
            self.assertIn(f"private theorem replay_slice_{c} : checkSliceFast ", snippet)
        self.assertIn("checkBilinearTensor_of_fast ", snippet)

        rc, stdout, stderr = _run_lean(snippet, timeout=90)
        self.assertEqual(rc, 0, f"Lean failed (rc={rc}):\n{stderr}\n{stdout}")
        parsed_ax, ax_err = replay._CHECK_AXIOMS.verify_axioms_output(
            stdout + "\n" + stderr, set(req_thms)
        )
        self.assertEqual(ax_err, [])
        for name, axs in parsed_ax.items():
            self.assertEqual(
                set(axs) - STANDARD_AXIOMS,
                set(),
                f"Non-standard axioms on {name}: {axs}",
            )

    def test_fail_closed_on_missing_or_duplicate_slice_in_composition(self) -> None:
        # Use ML078-1 (small, fast 4x8x8 case with n_c=8).
        raw = (
            REPO_ROOT / "challenges/ML078/v1/examples/reference_ML078-1.sbean"
        ).read_text(encoding="utf-8")
        low = sbean.lower_sbean_to_race_ir(raw)
        ok, _cost, err, snippet, _req, _thm = replay._build_open_race_snippet(
            self.ml078, low.ir_dict["plan"]
        )
        self.assertTrue(ok, err)

        # 1) Missing slice 7: replace list [0, 1, 2, 3, 4, 5, 6, 7] with [0, 1, 2, 3, 4, 5, 6].
        missing_snip = snippet.replace(
            "[0, 1, 2, 3, 4, 5, 6, 7]", "[0, 1, 2, 3, 4, 5, 6]"
        )
        self.assertNotEqual(missing_snip, snippet)
        rc_miss, _out, _err = _run_lean(missing_snip, timeout=60)
        self.assertNotEqual(rc_miss, 0, "Lean unexpectedly accepted missing slice!")

        # 2) Duplicate slice list [0..6, 6] CANNOT bypass a broken slice 7!
        dup_list_broken = snippet.replace(
            "[0, 1, 2, 3, 4, 5, 6, 7]", "[0, 1, 2, 3, 4, 5, 6, 6]"
        ).replace(
            "entries := [", "entries := [TensorEntry.mk 0 0 7 99, ", 1
        )
        self.assertNotEqual(dup_list_broken, snippet)
        rc_dup, _out, _err = _run_lean(dup_list_broken, timeout=60)
        self.assertNotEqual(rc_dup, 0, "Lean unexpectedly accepted duplicate slice list with broken slice 7!")

        # 3) Missing proof obligation (dropped replay_slice_3 line) must fail.
        dropped = "\n".join(
            ln for ln in snippet.splitlines() if "private theorem replay_slice_3" not in ln
        )
        rc_drop, _out, _err = _run_lean(dropped, timeout=60)
        self.assertNotEqual(rc_drop, 0, "Lean unexpectedly accepted dropped slice theorem!")

        # 4) Reusing replay_slice_6 in slot 7 CANNOT bypass a broken slice 7.
        # Mutate the final term's w-entry targeting slice 7 (or add an extra entry in slice 7).
        broken_slice7 = snippet.replace(
            "replay_slice_7⟩", "replay_slice_6⟩"
        ).replace(
            "entries := [", "entries := [TensorEntry.mk 0 0 7 99, ", 1
        )
        self.assertNotEqual(broken_slice7, snippet)
        rc_broken, _out, _err = _run_lean(broken_slice7, timeout=60)
        self.assertNotEqual(rc_broken, 0, "Lean unexpectedly accepted reused slice proof for broken slice 7!")

    def test_fail_closed_on_tampered_slice_coefficient(self) -> None:
        raw = (
            REPO_ROOT / "challenges/ML078/v1/examples/reference_ML078-1.sbean"
        ).read_text(encoding="utf-8")
        low = sbean.lower_sbean_to_race_ir(raw)
        plan = dict(low.ir_dict["plan"])
        terms = [dict(t) for t in plan["terms"]]
        # Tamper a single nonzero w-coefficient in term 0 (flip sign).
        w0 = list(terms[0]["w"])
        idx0, coeff0 = w0[0]
        w0[0] = [idx0, -coeff0]
        terms[0]["w"] = w0
        plan["terms"] = terms

        ok, _cost, err, snip_false, req_thms, _thm = replay._build_open_race_snippet(
            self.ml078, plan
        )
        self.assertFalse(ok)
        self.assertIsNotNone(err)
        self.assertIn("checkBilinearTensor_false_of_sliceFast_false", snip_false)
        rc_false, stdout, stderr = _run_lean(snip_false, timeout=60)
        self.assertEqual(rc_false, 0, f"Lean failed to refute tampered slice:\n{stderr}\n{stdout}")
        parsed_ax, ax_err = replay._CHECK_AXIOMS.verify_axioms_output(
            stdout + "\n" + stderr, set(req_thms)
        )
        self.assertEqual(ax_err, [])
        for name, axs in parsed_ax.items():
            self.assertEqual(set(axs) - STANDARD_AXIOMS, set(), f"{name}: {axs}")

        # Verify attempting to claim the tampered slice = true fails closed.
        forged_true = snip_false.replace(
            "= false :=\n  checkBilinearTensor_false_of_sliceFast_false",
            "= true :=\n  checkBilinearTensor_false_of_sliceFast_false",
        )
        self.assertNotEqual(forged_true, snip_false)
        rc_forged, _out, _err = _run_lean(forged_true, timeout=60)
        self.assertNotEqual(rc_forged, 0, "Lean unexpectedly accepted forged true theorem!")


if __name__ == "__main__":
    unittest.main()
