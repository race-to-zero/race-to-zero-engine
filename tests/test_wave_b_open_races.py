# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Batched Lean 4.14.0 verification & regression tests for all 66 open races (Wave A/B)."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay
from checkers.bean import sbean

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _lean_available() -> bool:
    return bool(shutil.which("lake") or (Path.home() / ".elan" / "bin" / "lake").is_file())


class TestWaveBOpenRaces(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(
            (REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8")
        )
        cls.races = cls.open_doc["races"]
        cls.new_races = [r for r in cls.races if r["race_id"] not in ("N03", "O02")]

    def test_open_races_manifest_counts_and_safety_gates(self) -> None:
        self.assertEqual(self.open_doc["schema_version"], "rtz-open-races-v1")
        self.assertEqual(len(self.races), 66)
        self.assertEqual(len(self.new_races), 64)
        self.assertEqual(self.open_doc["primary_open_count"], 58)
        self.assertEqual(self.open_doc["classical_open_count"], 8)
        self.assertEqual(self.open_doc["total_open_case_count"], 198)

        closed_gm = {"L05", "L06", "M01", "M02", "M03", "M04", "M05", "M06"}
        for entry in self.races:
            rid = entry["race_id"]
            self.assertNotIn(rid, closed_gm, f"gm-held race {rid} must stay closed")
            self.assertFalse(entry["requires_backward"], rid)
            self.assertFalse(entry["timing_only"], rid)
            self.assertEqual(entry["activation_status"], "open", rid)
            self.assertEqual(entry["production_clearance"], "cleared_clean_room_apache2", rid)
            if entry["checker_family"] == "ExactTilingSchedule":
                self.assertTrue(
                    entry.get("scope_disclaimer"),
                    f"ExactTilingSchedule race {rid} must carry explicit scope_disclaimer",
                )

    def test_all_64_new_races_validate_lower_and_batched_lean_replay(self) -> None:
        by_family: dict[str, list[tuple[str, str, str, list[str]]]] = {}
        static_invalid_rejects = 0

        for entry in self.new_races:
            rid = entry["race_id"]
            pkg = REPO_ROOT / entry["package_path"]
            for label, fpath, expect_ok in (
                ("base", pkg / "baseline.sbean", True),
                ("ref", pkg / "reference.sbean", True),
                ("inv", pkg / "tests" / "invalid_case1.sbean", False),
            ):
                raw = fpath.read_text(encoding="utf-8")
                if expect_ok:
                    val = sbean.validate_sbean(raw)
                    self.assertTrue(val.valid, f"{rid} {label}: {val.reason}")
                    low = sbean.lower_sbean_to_race_ir(raw)
                else:
                    try:
                        sbean.validate_sbean(raw)
                        low = sbean.lower_sbean_to_race_ir(raw)
                    except sbean.SBeanError:
                        static_invalid_rejects += 1
                        continue
                ok, cost, err, snippet, req_thms, _ = replay._build_open_race_snippet(
                    entry, low.ir_dict["plan"]
                )
                self.assertEqual(ok, expect_ok, f"{rid} {label}: {err}")
                case_obj = next(c for c in entry["cases"] if c["case_id"] == low.case_id)
                if label == "base":
                    self.assertEqual(cost, case_obj["baseline_cost"], f"{rid} base cost")
                elif label == "ref":
                    self.assertEqual(cost, case_obj["reference_cost"], f"{rid} ref cost")
                    self.assertLessEqual(cost, case_obj["baseline_cost"], f"{rid} ref > base")
                by_family.setdefault(entry["checker_family"], []).append(
                    (rid, label, snippet, req_thms)
                )

        self.assertEqual(len(by_family), 6)
        total_lean = sum(len(v) for v in by_family.values())
        self.assertEqual(total_lean + static_invalid_rejects, 64 * 3)

        if not _lean_available():
            self.skipTest("Lean 4.14.0 Lake toolchain not available")

        lake = replay._CHECK_AXIOMS.find_lake_binary()
        for fam, items in sorted(by_family.items()):
            with self.subTest(family=fam):
                imports = sorted(
                    {
                        ln
                        for _, _, sn, _ in items
                        for ln in sn.splitlines()
                        if ln.startswith("import ") or ln.startswith("open ")
                    }
                )
                lines = (
                    [l for l in imports if l.startswith("import ")]
                    + [l for l in imports if l.startswith("open ")]
                    + [""]
                )
                all_req: set[str] = set()
                master_thms: set[str] = set()
                for idx, (rid, label, sn, req_thms) in enumerate(items):
                    ns = f"C_{rid}_{label}_{idx}"
                    body = [
                        l
                        for l in sn.splitlines()
                        if not l.startswith("import ")
                        and not l.startswith("open ")
                        and not l.startswith("#print axioms ")
                    ]
                    lines.append(f"namespace {ns}")
                    lines.extend(body)
                    lines.append(f"end {ns}")
                    lines.append(f"#print axioms {ns}.replay_check")
                    all_req.add(f"{ns}.replay_check")
                    for rt in req_thms:
                        if rt != "replay_check":
                            master_thms.add(rt)
                for mt in sorted(master_thms):
                    lines.append(f"#print axioms {mt}")
                    all_req.add(mt)

                with tempfile.TemporaryDirectory(prefix=f"rtz_wb_{fam}_") as td:
                    lp = Path(td) / f"WaveB_{fam}.lean"
                    lp.write_text("\n".join(lines) + "\n", encoding="utf-8")
                    proc = subprocess.run(
                        [lake, "env", "lean", str(lp)],
                        cwd=replay._LEAN_DIR,
                        capture_output=True,
                        text=True,
                        timeout=240,
                        check=False,
                    )
                combined = proc.stdout + "\n" + proc.stderr
                self.assertEqual(proc.returncode, 0, f"{fam} Lean failure:\n{combined[:2000]}")
                parsed, ax_errs = replay._CHECK_AXIOMS.verify_axioms_output(combined, all_req)
                self.assertEqual(ax_errs, [], f"{fam} axiom errors: {ax_errs}")
                for thm_name, axs in parsed.items():
                    self.assertTrue(set(axs).issubset(ALLOWED_AXIOMS), f"{thm_name}: {axs}")

    def test_verify_sbean_bytes_one_per_family(self) -> None:
        if not _lean_available():
            self.skipTest("Lean 4.14.0 Lake toolchain not available")
        for fpath, expected_ok in (
            ("challenges/A05/v1/reference.sbean", True),
            ("challenges/S01/v1/reference.sbean", True),
            ("challenges/O01/v1/reference.sbean", True),
            ("challenges/A04/v1/reference.sbean", True),
            ("challenges/O04/v1/reference.sbean", True),
            ("challenges/CL04/v1/reference.sbean", True),
            ("challenges/CL04/v1/tests/invalid_case1.sbean", False),
        ):
            with self.subTest(path=fpath):
                rec = replay.verify_sbean_bytes((REPO_ROOT / fpath).read_bytes())
                self.assertEqual(rec["accepted"], expected_ok, rec)
                self.assertEqual(rec["source_kind"], "sbean")
                self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))


if __name__ == "__main__":
    unittest.main()
