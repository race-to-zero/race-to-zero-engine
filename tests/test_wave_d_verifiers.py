# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Wave D verifier, Safe Bean v2, semantic, replay, and Lean 4.14.0 axiom tests.

Verifies:
- `PolyDAGApprox.lean` (`poly_dag_approx`)
- `CoupledHierarchySchedule.lean` (`hier_schedule`)
- `JointCommComputeSchedule.lean` (`comm_comp_schedule`)
- Safe Bean v2 lifted bounds and round-trip parsing/canonicalization
- Semantic & replay wiring (positive + adversarial negative cases)
- Real Lean 4.14.0 kernel replay via isolated temp `.olean` compilation
  (never modifies shared `.lake/build`) and `#print axioms` check.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges import contracts as rtz_contracts
from checkers import replay, semantic
from checkers.bean import sbean

LEAN_DIR = REPO_ROOT / "checkers" / "lean"
FAMILIES_DIR = LEAN_DIR / "RaceToZero" / "Families"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _parse_axioms(output: str) -> dict[str, set[str]]:
    res: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, flags=re.DOTALL):
        raw = m.group(2).strip()
        res[m.group(1)] = {x.strip() for x in raw.split(",") if x.strip()} if raw else set()
    for m2 in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        res[m2.group(1)] = set()
    return res


def _resolve_lean_env() -> tuple[str, str]:
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"],
        cwd=str(LEAN_DIR),
        text=True,
    ).strip()
    orig_lp = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(LEAN_DIR),
        text=True,
    ).strip()
    return lean_bin, orig_lp


def _build_temp_wave_d_oleans(tmp_dir: Path) -> Path:
    """Compile the 3 standalone Wave D Lean modules into a temp LEAN_PATH dir."""
    out_dir = tmp_dir / "RaceToZero" / "Families"
    out_dir.mkdir(parents=True, exist_ok=True)
    lean_bin, orig_lp = _resolve_lean_env()
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{tmp_dir}:{orig_lp}" if orig_lp else str(tmp_dir)
    for mod in ("PolyDAGApprox", "CoupledHierarchySchedule", "JointCommComputeSchedule"):
        src = FAMILIES_DIR / f"{mod}.lean"
        olean = out_dir / f"{mod}.olean"
        proc = subprocess.run(
            [lean_bin, str(src), "-o", str(olean)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(f"Lean compile failed for {mod}:\n{proc.stdout}\n{proc.stderr}")
    return tmp_dir


def _run_lean_snippet_with_temp_path(snippet: str, lean_path_dir: Path, tmp_dir: Path, tag: str) -> dict[str, set[str]]:
    sp = tmp_dir / f"{tag}.lean"
    sp.write_text(snippet, encoding="utf-8")
    lean_bin, orig_lp = _resolve_lean_env()
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{lean_path_dir}:{orig_lp}" if orig_lp else str(lean_path_dir)
    proc = subprocess.run(
        [lean_bin, str(sp)],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        raise AssertionError(f"Lean snippet {tag} failed (exit {proc.returncode}):\n{combined}")
    return _parse_axioms(combined)


def _make_wave_d_registries(tmp_dir: Path) -> tuple[Path, Path, dict[str, dict]]:
    open_races = {
        "W01": {
            "race_id": "W01",
            "activation_status": "open",
            "slug": "wd01-poly-dag-v1",
            "spec_version": 1,
            "checker_family": "PolyDAGApprox",
            "alg_block": "poly_dag_approx",
            "cases": [
                {
                    "case_id": "W01-SIGN",
                    "spec_data": {
                        "domain_scale": 10,
                        "domain_lo": 5,
                        "domain_hi": 10,
                        "eps_num": 1,
                        "eps_den": 2,
                        "targets": ["sign_one"],
                        "max_nodes": 32,
                        "max_muls": 16,
                        "max_terms": 16,
                        "max_coeff_abs": 1000000,
                        "max_denom": 1000000,
                        "work_scale": 1000,
                        "max_intervals": 64,
                    },
                },
                {
                    "case_id": "W01-INVSQRT",
                    "spec_data": {
                        "domain_scale": 10,
                        "domain_lo": 9,
                        "domain_hi": 11,
                        "eps_num": 1,
                        "eps_den": 10,
                        "targets": ["inv_sqrt"],
                        "max_nodes": 32,
                        "max_muls": 16,
                        "max_terms": 16,
                        "max_coeff_abs": 1000000,
                        "max_denom": 1000000,
                        "work_scale": 10000,
                        "max_intervals": 64,
                    },
                },
                {
                    "case_id": "W01-SPECTRAL",
                    "spec_data": {
                        "domain_scale": 10,
                        "domain_lo": 0,
                        "domain_hi": 10,
                        "eps_num": 1,
                        "eps_den": 5,
                        "targets": [{"kind": "spectral_filter", "param_num": 1, "param_den": 1}],
                        "max_nodes": 32,
                        "max_muls": 16,
                        "max_terms": 16,
                        "max_coeff_abs": 1000000,
                        "max_denom": 1000000,
                        "work_scale": 10000,
                        "max_intervals": 64,
                    },
                },
                {
                    "case_id": "W01-CLIP",
                    "spec_data": {
                        "domain_scale": 10,
                        "domain_lo": -5,
                        "domain_hi": 5,
                        "eps_num": 1,
                        "eps_den": 4,
                        "targets": ["smooth_clip"],
                        "max_nodes": 32,
                        "max_muls": 16,
                        "max_terms": 16,
                        "max_coeff_abs": 1000000,
                        "max_denom": 1000000,
                        "work_scale": 10000,
                        "max_intervals": 64,
                    },
                },
                {
                    "case_id": "W01-MULTI",
                    "spec_data": {
                        "domain_scale": 10,
                        "domain_lo": 5,
                        "domain_hi": 10,
                        "eps_num": 1,
                        "eps_den": 2,
                        "targets": ["sign_one", "smooth_clip"],
                        "max_nodes": 32,
                        "max_muls": 16,
                        "max_terms": 16,
                        "max_coeff_abs": 1000000,
                        "max_denom": 1000000,
                        "work_scale": 10000,
                        "max_intervals": 64,
                    },
                },
            ],
        },
        "W02": {
            "race_id": "W02",
            "activation_status": "open",
            "slug": "wd02-hier-sched-v1",
            "spec_version": 1,
            "checker_family": "CoupledHierarchySchedule",
            "alg_block": "hier_schedule",
            "cases": [
                {
                    "case_id": "W02-1",
                    "spec_data": {
                        "num_nodes": 4,
                        "reg_capacity": 6,
                        "sram_capacity": 10,
                        "allow_recompute": True,
                        "max_instrs": 32,
                        "w_hbm": 10,
                        "w_sram": 2,
                        "w_remat": 5,
                        "nodes": [
                            {"id": 0, "deps": [], "size": 2, "recompute_cost": 0, "is_input": True, "is_output": False},
                            {"id": 1, "deps": [], "size": 2, "recompute_cost": 0, "is_input": True, "is_output": False},
                            {"id": 2, "deps": [0, 1], "size": 2, "recompute_cost": 3, "is_input": False, "is_output": False},
                            {"id": 3, "deps": [0, 2], "size": 2, "recompute_cost": 4, "is_input": False, "is_output": True},
                        ],
                    },
                },
                {
                    "case_id": "W02-NOREC",
                    "spec_data": {
                        "num_nodes": 4,
                        "reg_capacity": 6,
                        "sram_capacity": 10,
                        "allow_recompute": False,
                        "max_instrs": 32,
                        "w_hbm": 10,
                        "w_sram": 2,
                        "w_remat": 5,
                        "nodes": [
                            {"id": 0, "deps": [], "size": 2, "recompute_cost": 0, "is_input": True, "is_output": False},
                            {"id": 1, "deps": [], "size": 2, "recompute_cost": 0, "is_input": True, "is_output": False},
                            {"id": 2, "deps": [0, 1], "size": 2, "recompute_cost": 3, "is_input": False, "is_output": False},
                            {"id": 3, "deps": [0, 2], "size": 2, "recompute_cost": 4, "is_input": False, "is_output": True},
                        ],
                    },
                },
            ],
        },
        "W03": {
            "race_id": "W03",
            "activation_status": "open",
            "slug": "wd03-comm-comp-v1",
            "spec_version": 1,
            "checker_family": "JointCommComputeSchedule",
            "alg_block": "comm_comp_schedule",
            "cases": [
                {
                    "case_id": "W03-1",
                    "spec_data": {
                        "num_ranks": 3,
                        "num_chunks": 3,
                        "num_tasks": 2,
                        "port_limit": 1,
                        "compute_slots": 2,
                        "max_events": 32,
                        "max_makespan": 20,
                        "chunk_sizes": [1, 2, 1],
                        "edges": [
                            [0, 1, 1, 1],
                            [1, 2, 1, 1],
                            [0, 2, 2, 1],
                        ],
                        "tasks": [
                            {"id": 0, "rank": 1, "deps_chunks": [0], "deps_tasks": [], "min_dur": 2, "out_chunks": [1], "compute_slots": 1},
                            {"id": 1, "rank": 2, "deps_chunks": [1], "deps_tasks": [0], "min_dur": 1, "out_chunks": [2], "compute_slots": 2},
                        ],
                        "init_chunks": [[0, 0]],
                        "target_chunks": [[2, 2]],
                        "target_tasks": [0, 1],
                    },
                },
            ],
        },
    }
    open_races_path = tmp_dir / "open_races_wd.json"
    open_races_path.write_text(
        json.dumps({"schema_version": "rtz-open-races-v1", "races": list(open_races.values())}),
        encoding="utf-8",
    )

    base_contracts = rtz_contracts.load_race_contracts()
    for rid in ("W01", "W02", "W03"):
        base_contracts["races"][rid] = {
            "accepted_kinds": ["alg"],
            "requires_backward": False,
            "resource_limits": {
                "max_sbean_bytes": sbean.MAX_SBEAN_V2_BYTES,
                "max_sbean_lines": sbean.MAX_SBEAN_V2_LINES,
                "max_ast_nodes": 8192,
            },
        }
    contracts_path = tmp_dir / "contracts_wd.json"
    contracts_path.write_text(json.dumps(base_contracts), encoding="utf-8")
    return open_races_path, contracts_path, open_races


SAMPLE_W01_SIGN = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-SIGN
#@parent baseline
alg wd01_newton_schulz {
  poly_dag_approx ps_dag(outputs: 1) {
    n0 = var();
    n1 = mul(n0, n0);
    n2 = mul(n1, n0);
    n3 = lincomb([(n0, 3, 2), (n2, -1, 2)]);
    out[0] = n3;
  }
}
"""

SAMPLE_W01_INVSQRT = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-INVSQRT
#@parent baseline
alg wd01_invsqrt_lin {
  poly_dag_approx invs(outputs: 1) {
    n0 = var();
    n1 = const(3, 2);
    n2 = lincomb([(n0, -1, 2), (n1, 1, 1)]);
    out[0] = n2;
  }
}
"""

SAMPLE_W01_SPECTRAL = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-SPECTRAL
#@parent baseline
alg wd01_spectral_lin {
  poly_dag_approx specf(outputs: 1) {
    n0 = var();
    n1 = const(1, 2);
    n2 = lincomb([(n0, 1, 2), (n1, 0, 1)]);
    out[0] = n2;
  }
}
"""

SAMPLE_W01_CLIP = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-CLIP
#@parent baseline
alg wd01_clip_lin {
  poly_dag_approx sclip(outputs: 1) {
    n0 = var();
    n1 = lincomb([(n0, 2, 3)]);
    out[0] = n1;
  }
}
"""

SAMPLE_W01_MULTI = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-MULTI
#@parent baseline
alg wd01_multi_out {
  poly_dag_approx mdag(outputs: 2) {
    n0 = var();
    n1 = mul(n0, n0);
    n2 = mul(n1, n0);
    n3 = lincomb([(n0, 3, 2), (n2, -1, 2)]);
    n4 = lincomb([(n0, 1, 2)]);
    out[0] = n3;
    out[1] = n4;
  }
}
"""

SAMPLE_W02_REMAT = """\
#@sbean version=2
#@kind alg
#@race W02
#@spec_version 1
#@case W02-1
#@parent baseline
alg wd02_hier_remat {
  hier_schedule h1(reg_capacity: 6, sram_capacity: 10, allow_recompute: true) {
    hbm_load(0);
    hbm_load(1);
    sram_load(0);
    sram_load(1);
    compute(2);
    free_reg(2);
    recompute(2);
    sram_store(2);
    free_reg(1);
    compute(3);
    sram_store(3);
    hbm_store(3);
    free_reg(0);
    free_reg(2);
    free_reg(3);
    free_sram(0);
    free_sram(1);
    free_sram(2);
    free_sram(3);
  }
}
"""

SAMPLE_W03_OVERLAP = """\
#@sbean version=2
#@kind alg
#@race W03
#@spec_version 1
#@case W03-1
#@parent baseline
alg wd03_comm_comp_unordered {
  comm_comp_schedule s1(ranks: 3, chunks: 3, tasks: 2) {
    exec(rank: 2, task: 1, start: 7, dur: 1);
    send(1 -> 2, chunk: 1, start: 4, dur: 3);
    exec(rank: 1, task: 0, start: 2, dur: 2);
    send(0 -> 1, chunk: 0, start: 0, dur: 2);
  }
}
"""


class TestWaveDVerifiers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._td = tempfile.TemporaryDirectory(prefix="rtz_wave_d_test_")
        cls.tmp = Path(cls._td.name)
        cls.open_races_path, cls.contracts_path, cls.open_races = _make_wave_d_registries(cls.tmp)
        cls.lean_path_dir = _build_temp_wave_d_oleans(cls.tmp / "oleans")

    @classmethod
    def tearDownClass(cls) -> None:
        cls._td.cleanup()

    def _replay_snippet(self, race_id: str, sbean_text: str, tag: str) -> tuple[bool, int, str | None, dict[str, set[str]]]:
        doc = sbean.parse_sbean(sbean_text)
        sbean.validate_sbean(sbean_text, contracts_path=self.contracts_path, open_races_path=self.open_races_path)
        lowered = sbean.lower_sbean_to_race_ir(doc, open_races_path=self.open_races_path)
        entry = self.open_races[race_id]
        ok, cost, err, snippet, req_thms, _ = replay._build_open_race_snippet(entry, lowered.ir_dict["plan"])
        axioms_map = _run_lean_snippet_with_temp_path(snippet, self.lean_path_dir, self.tmp, tag)
        for thm in req_thms:
            self.assertIn(thm, axioms_map, f"Missing axioms output for {thm}")
            self.assertTrue(axioms_map[thm].issubset(ALLOWED_AXIOMS), f"Bad axioms for {thm}: {axioms_map[thm]}")
        return ok, cost, err, axioms_map

    def test_lean_files_pure_core_hygiene(self) -> None:
        for mod in ("PolyDAGApprox", "CoupledHierarchySchedule", "JointCommComputeSchedule"):
            raw = (FAMILIES_DIR / f"{mod}.lean").read_text(encoding="utf-8")
            code = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
            code = re.sub(r"--[^\n]*", "", code)
            self.assertNotIn("native_decide", code)
            self.assertIsNone(re.search(r"\bsorry\b", code))
            self.assertIsNone(re.search(r"^\s*axiom\b", code, re.MULTILINE))
            self.assertNotIn("import Mathlib", code)

    def test_sbean_v2_lifted_bounds_and_payload_ceiling(self) -> None:
        self.assertEqual(sbean.MAX_ALG_BILIN_DIM, 128)
        self.assertEqual(sbean.MAX_ALG_BILIN_RANK, 256)
        self.assertEqual(sbean.MAX_ALG_FUSION_INSTRS, 1024)
        self.assertEqual(sbean.MAX_ALG_COMMSCHED_RANKS, 32)
        self.assertEqual(sbean.MAX_ALG_COMMSCHED_CHUNKS, 64)
        self.assertEqual(sbean.MAX_ALG_COMMSCHED_TRANSFERS, 1024)
        self.assertEqual(sbean.MAX_SBEAN_V2_BYTES, 131_072)

        # Valid > 64 KiB and <= 128 KiB .sbean v2 accepted; > 128 KiB rejected.
        pad_comment = "// " + ("a" * 70_000) + "\n"
        big_ok = SAMPLE_W02_REMAT + pad_comment
        self.assertGreater(len(big_ok.encode("utf-8")), 65_536)
        self.assertLessEqual(len(big_ok.encode("utf-8")), 131_072)
        doc = sbean.parse_sbean(big_ok)
        self.assertEqual(doc.header.race, "W02")

        too_big = SAMPLE_W02_REMAT + ("// " + ("b" * 132_000) + "\n")
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean(too_big)

    def test_sbean_v2_roundtrip_and_canonicalization(self) -> None:
        for src in (SAMPLE_W01_SIGN, SAMPLE_W01_MULTI, SAMPLE_W02_REMAT, SAMPLE_W03_OVERLAP):
            c1, h1 = sbean.canonicalize_sbean(src)
            noisy = src.replace("alg ", "// lead\nalg   ", 1)
            c2, h2 = sbean.canonicalize_sbean(noisy)
            self.assertEqual(c1, c2)
            self.assertEqual(h1, h2)
            c3, h3 = sbean.canonicalize_sbean(c1)
            self.assertEqual(c1, c3)
            self.assertEqual(h1, h3)

    def test_sbean_v2_adversarial_rejections(self) -> None:
        bad_cases = [
            ("zero const den", SAMPLE_W01_INVSQRT.replace("const(3, 2)", "const(3, 0)")),
            ("zero lincomb den", SAMPLE_W01_SIGN.replace("(n0, 3, 2)", "(n0, 3, 0)")),
            ("zero lincomb num", SAMPLE_W01_SIGN.replace("(n0, 3, 2)", "(n0, 0, 2)")),
            ("forward ref", SAMPLE_W01_SIGN.replace("n1 = mul(n0, n0);", "n1 = mul(n2, n0);")),
            ("non-increasing lincomb", SAMPLE_W01_SIGN.replace("[(n0, 3, 2), (n2, -1, 2)]", "[(n2, -1, 2), (n0, 3, 2)]")),
            ("missing output", SAMPLE_W01_MULTI.replace("    out[1] = n4;\n", "")),
            ("duplicate output", SAMPLE_W01_MULTI.replace("out[1] = n4;", "out[0] = n4;")),
            ("reg cap 0", SAMPLE_W02_REMAT.replace("reg_capacity: 6", "reg_capacity: 0")),
            ("sram < reg", SAMPLE_W02_REMAT.replace("sram_capacity: 10", "sram_capacity: 4")),
            ("unknown hier op", SAMPLE_W02_REMAT.replace("hbm_load(0);", "dma_copy(0);")),
            ("empty hier block", SAMPLE_W02_REMAT.split("{\n")[0] + "{\n  hier_schedule h1(reg_capacity: 6, sram_capacity: 10, allow_recompute: true) {}\n}\n"),
            ("send self loop", SAMPLE_W03_OVERLAP.replace("send(0 -> 1,", "send(0 -> 0,")),
            ("send dur 0", SAMPLE_W03_OVERLAP.replace("dur: 2);", "dur: 0);", 1)),
            ("exec oob task", SAMPLE_W03_OVERLAP.replace("task: 1,", "task: 9,")),
            ("unknown cc event", SAMPLE_W03_OVERLAP.replace("exec(rank: 2, task: 1, start: 7, dur: 1);", "wait(rank: 2, task: 1, start: 7, dur: 1);")),
            ("json wrapper", "#@sbean version=2\n#@kind alg\n#@race W01\n#@spec_version 1\n#@case W01-SIGN\n#@parent baseline\n{\"nodes\": []}\n"),
        ]
        for label, payload in bad_cases:
            with self.subTest(label=label):
                with self.assertRaises(sbean.SBeanError):
                    sbean.parse_sbean_alg(payload)

    def test_poly_dag_approx_positive_and_negative_lean(self) -> None:
        ok, cost, err, _ = self._replay_snippet("W01", SAMPLE_W01_SIGN, "wd01_sign_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 2)

        ok, cost, err, _ = self._replay_snippet("W01", SAMPLE_W01_INVSQRT, "wd01_invsqrt_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 0)

        # Spectral filter note: replace zero lincomb term with pure linear x/2
        spectral = SAMPLE_W01_SPECTRAL.replace(
            "    n1 = const(1, 2);\n    n2 = lincomb([(n0, 1, 2), (n1, 0, 1)]);\n    out[0] = n2;",
            "    n1 = lincomb([(n0, 1, 2)]);\n    out[0] = n1;",
        )
        ok, cost, err, _ = self._replay_snippet("W01", spectral, "wd01_spectral_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 0)

        ok, cost, err, _ = self._replay_snippet("W01", SAMPLE_W01_CLIP, "wd01_clip_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 0)

        ok, cost, err, _ = self._replay_snippet("W01", SAMPLE_W01_MULTI, "wd01_multi_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 2)

        # Negative: exceeds error bound (constant 0 approximating sign_one on [0.5, 1])
        bad_err = """\
#@sbean version=2
#@kind alg
#@race W01
#@spec_version 1
#@case W01-SIGN
#@parent baseline
alg wd01_bad_err {
  poly_dag_approx bdag(outputs: 1) {
    n0 = const(0, 1);
    out[0] = n0;
  }
}
"""
        ok, _, _, _ = self._replay_snippet("W01", bad_err, "wd01_sign_neg_err")
        self.assertFalse(ok)

        # Semantic dispatch (replay_lean=False)
        sem_ok = semantic.verify_race_semantics(
            "W01", SAMPLE_W01_SIGN, replay_lean=False,
            contracts_path=self.contracts_path, open_races_path=self.open_races_path,
        )
        self.assertEqual(sem_ok.status, "passed")
        self.assertEqual(sem_ok.derived_cost, 2)

        sem_bad = semantic.verify_race_semantics(
            "W01", bad_err, replay_lean=False,
            contracts_path=self.contracts_path, open_races_path=self.open_races_path,
        )
        self.assertEqual(sem_bad.status, "failed")
        self.assertFalse(sem_bad.math_ok)

    def test_hier_schedule_positive_and_negative_lean(self) -> None:
        # hbm_load 0,1 (4) + hbm_store 3 (2) => hbm=6*10=60
        # sram_load 0,1 (4) + sram_store 2,3 (4) => sram=8*2=16
        # recompute 2 (3) => remat=3*5=15; total = 91
        ok, cost, err, _ = self._replay_snippet("W02", SAMPLE_W02_REMAT, "wd02_pos_remat")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 91)

        # Negative 1: reg capacity overflow (loading/computing 4 nodes of size 2 > reg_cap 6)
        bad_reg = SAMPLE_W02_REMAT.replace("    free_reg(2);\n    recompute(2);\n", "    compute(3);\n")
        ok, _, _, _ = self._replay_snippet("W02", bad_reg, "wd02_neg_reg")
        self.assertFalse(ok)

        # Negative 2: missing HBM output store
        bad_out = SAMPLE_W02_REMAT.replace("    hbm_store(3);\n", "")
        ok, _, _, _ = self._replay_snippet("W02", bad_out, "wd02_neg_out")
        self.assertFalse(ok)

        # Negative 3: recompute disallowed
        bad_norec = SAMPLE_W02_REMAT.replace("W02-1", "W02-NOREC").replace("allow_recompute: true", "allow_recompute: false")
        ok, _, _, _ = self._replay_snippet("W02", bad_norec, "wd02_neg_norec")
        self.assertFalse(ok)

        # Negative 4: missing dep in Registers (free_reg(0) before compute(3))
        bad_dep = SAMPLE_W02_REMAT.replace(
            "    sram_store(2);\n    free_reg(1);\n    compute(3);",
            "    sram_store(2);\n    free_reg(1);\n    free_reg(0);\n    compute(3);",
        )
        ok, _, _, _ = self._replay_snippet("W02", bad_dep, "wd02_neg_dep")
        self.assertFalse(ok)

        sem = semantic.verify_race_semantics(
            "W02", SAMPLE_W02_REMAT, replay_lean=False,
            contracts_path=self.contracts_path, open_races_path=self.open_races_path,
        )
        self.assertEqual(sem.status, "passed")
        self.assertEqual(sem.derived_cost, 91)

    def test_comm_comp_schedule_positive_and_negative_lean(self) -> None:
        ok, cost, err, _ = self._replay_snippet("W03", SAMPLE_W03_OVERLAP, "wd03_pos")
        self.assertTrue(ok, err)
        self.assertEqual(cost, 8)

        # Negative 1: send duration too short (dur 1 < latency 1 + bw 1 * size 1 = 2)
        bad_dur = SAMPLE_W03_OVERLAP.replace("send(0 -> 1, chunk: 0, start: 0, dur: 2);", "send(0 -> 1, chunk: 0, start: 0, dur: 1);")
        ok, _, _, _ = self._replay_snippet("W03", bad_dur, "wd03_neg_dur")
        self.assertFalse(ok)

        # Negative 2: dependency violation (task 0 starts before send(0->1) finishes)
        bad_dep = SAMPLE_W03_OVERLAP.replace("exec(rank: 1, task: 0, start: 2, dur: 2);", "exec(rank: 1, task: 0, start: 1, dur: 2);")
        ok, _, _, _ = self._replay_snippet("W03", bad_dep, "wd03_neg_dep")
        self.assertFalse(ok)

        # Negative 3: send port overlap (two sends from rank 0 overlapping at slot 0)
        bad_port = SAMPLE_W03_OVERLAP.replace(
            "    send(0 -> 1, chunk: 0, start: 0, dur: 2);",
            "    send(0 -> 1, chunk: 0, start: 0, dur: 2);\n    send(0 -> 2, chunk: 0, start: 0, dur: 3);",
        )
        ok, _, _, _ = self._replay_snippet("W03", bad_port, "wd03_neg_port")
        self.assertFalse(ok)

        # Negative 4: missing target task
        bad_tgt = SAMPLE_W03_OVERLAP.replace("    exec(rank: 2, task: 1, start: 7, dur: 1);\n", "")
        ok, _, _, _ = self._replay_snippet("W03", bad_tgt, "wd03_neg_tgt")
        self.assertFalse(ok)

        # Negative 5: duplicate task execution
        bad_dup = SAMPLE_W03_OVERLAP.replace(
            "    exec(rank: 2, task: 1, start: 7, dur: 1);",
            "    exec(rank: 2, task: 1, start: 7, dur: 1);\n    exec(rank: 2, task: 1, start: 9, dur: 1);",
        )
        ok, _, _, _ = self._replay_snippet("W03", bad_dup, "wd03_neg_dup")
        self.assertFalse(ok)

        sem = semantic.verify_race_semantics(
            "W03", SAMPLE_W03_OVERLAP, replay_lean=False,
            contracts_path=self.contracts_path, open_races_path=self.open_races_path,
        )
        self.assertEqual(sem.status, "passed")
        self.assertEqual(sem.derived_cost, 8)


if __name__ == "__main__":
    unittest.main()
