# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Verification tests for `challenges/M03/v1/{contract.lean,checker.lean}` and M03 v1 pipeline."""

from __future__ import annotations

import importlib.util
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import pipeline  # noqa: E402

LEAN_WORKSPACE = REPO_ROOT / "checkers" / "lean"
M03_V1_DIR = REPO_ROOT / "challenges" / "M03" / "v1"
CONTRACT_LEAN = M03_V1_DIR / "contract.lean"
CHECKER_LEAN = M03_V1_DIR / "checker.lean"
CHECK_AXIOMS_PATH = LEAN_WORKSPACE / "check_axioms.py"

REQUIRED_THEOREMS = frozenset({
    "RaceToZero.Challenges.M03V1.weights_shape",
    "RaceToZero.Challenges.M03V1.weights_row_l1_le_6",
    "RaceToZero.Challenges.M03V1.output_in_i32_when_input_bounded",
    "RaceToZero.Challenges.M03V1.checker_implies_m03v1_contract",
    "RaceToZero.Challenges.M03V1.reference_satisfies_contract_80",
    "RaceToZero.Challenges.M03V1.baseline_satisfies_contract_80",
    "RaceToZero.Challenges.M03V1.candidate48_satisfies_contract_48",
    "RaceToZero.Challenges.M03V1.candidate48_strict_improvement_over_baseline",
    "RaceToZero.Challenges.M03V1.candidate48_extensional_equiv_reference",
    "RaceToZero.Challenges.M03V1.invalid_bad_out0_rejected",
})


def _load_check_axioms():
    spec = importlib.util.spec_from_file_location("rtz_check_axioms_m03v1", CHECK_AXIOMS_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestM03ChallengeLean(unittest.TestCase):
    """Compile, typecheck, and axiom-audit `challenges/M03/v1/{contract,checker}.lean`."""

    def test_no_sorry_native_decide_or_custom_axioms_in_source(self) -> None:
        forbidden = re.compile(r"\b(sorry|admit|native_decide|axiom)\b")
        for path in (CONTRACT_LEAN, CHECKER_LEAN):
            text = path.read_text(encoding="utf-8")
            code_lines = [
                ln for ln in text.splitlines()
                if not ln.lstrip().startswith("--")
            ]
            # Strip block doc comments `/- ... -/`.
            code = re.sub(r"/-.*?-/", "", "\n".join(code_lines), flags=re.DOTALL)
            match = forbidden.search(code)
            if match is not None:
                self.fail(f"Forbidden token {match.group(0)!r} in {path}")

    def test_compile_contract_checker_and_verify_axioms(self) -> None:
        mod = _load_check_axioms()
        lake = mod.find_lake_binary()
        lake_lib = LEAN_WORKSPACE / ".lake" / "build" / "lib"

        with tempfile.TemporaryDirectory(prefix="rtz_m03v1_lean_") as td:
            tmp = pathlib.Path(td)
            contract_olean = tmp / "challenges" / "M03" / "v1" / "contract.olean"
            checker_olean = tmp / "challenges" / "M03" / "v1" / "checker.olean"
            contract_olean.parent.mkdir(parents=True, exist_ok=True)

            env = os.environ.copy()
            existing_lp = env.get("LEAN_PATH", "")
            env["LEAN_PATH"] = os.pathsep.join(
                p for p in (str(lake_lib), str(tmp), existing_lp) if p
            )

            # 1. Compile contract.lean -> temp dir (no .olean left in repo!).
            r1 = subprocess.run(
                [lake, "env", "lean", "-R", str(REPO_ROOT), str(CONTRACT_LEAN), "-o", str(contract_olean)],
                cwd=LEAN_WORKSPACE,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(r1.returncode, 0, msg=f"contract.lean failed:\n{r1.stdout}\n{r1.stderr}")

            # 2. Compile checker.lean -> temp dir.
            r2 = subprocess.run(
                [lake, "env", "lean", "-R", str(REPO_ROOT), str(CHECKER_LEAN), "-o", str(checker_olean)],
                cwd=LEAN_WORKSPACE,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(r2.returncode, 0, msg=f"checker.lean failed:\n{r2.stdout}\n{r2.stderr}")

            # 3. Run #print axioms on every required theorem.
            audit_file = tmp / "AuditM03V1.lean"
            audit_lines = ["import challenges.M03.v1.checker"] + [
                f"#print axioms {thm}" for thm in sorted(REQUIRED_THEOREMS)
            ]
            audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")

            r3 = subprocess.run(
                [lake, "env", "lean", str(audit_file)],
                cwd=LEAN_WORKSPACE,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(r3.returncode, 0, msg=f"Axiom audit failed:\n{r3.stdout}\n{r3.stderr}")
            combined = "\n".join(part for part in (r3.stdout, r3.stderr) if part)
            # Lean 4 wraps long `#print axioms` lists across lines; join before parsing.
            normalized = re.sub(r",\s*\n\s*", ", ", combined)
            parsed, errors = mod.verify_axioms_output(normalized, REQUIRED_THEOREMS)
            self.assertEqual(errors, [], msg=f"Axiom violations: {errors}\n{combined}")
            self.assertEqual(set(parsed.keys()), REQUIRED_THEOREMS)

        # Verify no stray .olean artifacts written into challenges/M03/v1/.
        self.assertEqual(list(M03_V1_DIR.glob("*.olean")), [])

    def test_m03_v1_sbean_pipeline_if_present(self) -> None:
        ref = M03_V1_DIR / "reference.sbean"
        base = M03_V1_DIR / "baseline.sbean"
        cand = M03_V1_DIR / "examples" / "candidate_48ops.sbean"
        wrong = M03_V1_DIR / "tests" / "wrong_math.sbean"
        bomb = M03_V1_DIR / "tests" / "compute_bomb.sbean"

        # Fall back to challenges/corpus/sbean equivalents if Agent 6 hasn't finished dropping M03/v1/.
        corpus = REPO_ROOT / "challenges" / "corpus" / "sbean"
        base_p = base if base.is_file() else corpus / "m03_baseline_80ops.sbean"
        ref_p = ref if ref.is_file() else base_p
        cand_p = cand if cand.is_file() else corpus / "m03_candidate_48ops.sbean"
        wrong_p = wrong if wrong.is_file() else corpus / "m03_wrong_math_valid_sbean.sbean"
        bomb_p = bomb if bomb.is_file() else corpus / "m03_compute_bomb.sbean"

        r_ref = pipeline.run_sbean_pipeline(ref_p, replay_lean=True)
        self.assertEqual(r_ref["dimensions"]["mathematical_correctness"]["status"], "proved", r_ref)
        self.assertEqual(r_ref["derived_cost"], 80)

        r_base = pipeline.run_sbean_pipeline(base_p, replay_lean=True)
        self.assertEqual(r_base["dimensions"]["mathematical_correctness"]["status"], "proved", r_base)
        self.assertEqual(r_base["derived_cost"], 80)

        r_cand = pipeline.run_sbean_pipeline(cand_p, incumbent_cost=80, replay_lean=True)
        self.assertEqual(r_cand["dimensions"]["mathematical_correctness"]["status"], "proved", r_cand)
        self.assertEqual(r_cand["derived_cost"], 48)
        self.assertTrue(r_cand["strict_reduction"])
        self.assertEqual(r_cand["savings_pct"], 40.0)
        self.assertTrue(r_cand["eligible_for_record"])

        r_wrong = pipeline.run_sbean_pipeline(wrong_p, incumbent_cost=80, replay_lean=True)
        self.assertEqual(r_wrong["dimensions"]["mathematical_correctness"]["status"], "failed")
        self.assertFalse(r_wrong["eligible_for_record"])

        r_bomb = pipeline.run_sbean_pipeline(bomb_p, replay_lean=True)
        self.assertEqual(r_bomb["dimensions"]["resource_boundedness"]["status"], "failed")
        self.assertFalse(r_bomb["eligible_for_record"])


if __name__ == "__main__":
    unittest.main()
