# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/challenge_generator.py and tools/replenishment.py."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean.sbean import parse_sbean  # noqa: E402
from tools.challenge_generator import (  # noqa: E402
    GENERATOR_REGISTRY,
    generate_h07_v2_successor,
    generate_linear_transform_package,
    write_generated_package,
)
from tools.replenishment import (  # noqa: E402
    _package_fingerprint,
    detect_replenishment_triggers,
    run_replenishment_staging,
)


def _eval_arith_sbean_polys(sbean_text: str) -> tuple[list[dict[tuple[int, ...], int]], int]:
    """Symbolically evaluate an `alg ... { dag expr { node tK = ...; out [...]; } }` program."""
    env: dict[str, dict[tuple[int, ...], int]] = {}
    muls = 0
    outs: list[dict[tuple[int, ...], int]] = []
    for raw_ln in sbean_text.splitlines():
        ln = raw_ln.strip()
        if ln.startswith("dag expr(inputs:"):
            n_in = int(ln.split("inputs:", 1)[1].split(",", 1)[0].strip())
            for i in range(n_in):
                env[f"in[{i}]"] = {(i,): 1}
        elif ln.startswith("node "):
            lhs, rhs = ln[5:].rstrip(";").split("=", 1)
            name = lhs.strip()
            expr = rhs.strip()
            op, args_raw = expr.split("(", 1)
            a_name, b_name = [x.strip() for x in args_raw.rstrip(")").split(",", 1)]
            pa, pb = env[a_name], env[b_name]
            if op == "add":
                out_p = dict(pa)
                for k, v in pb.items():
                    nv = out_p.get(k, 0) + v
                    if nv == 0:
                        out_p.pop(k, None)
                    else:
                        out_p[k] = nv
                env[name] = out_p
            elif op == "sub":
                out_p = dict(pa)
                for k, v in pb.items():
                    nv = out_p.get(k, 0) - v
                    if nv == 0:
                        out_p.pop(k, None)
                    else:
                        out_p[k] = nv
                env[name] = out_p
            elif op == "mul":
                muls += 1
                out_p: dict[tuple[int, ...], int] = {}
                for k1, v1 in pa.items():
                    for k2, v2 in pb.items():
                        key = tuple(sorted(k1 + k2))
                        nv = out_p.get(key, 0) + v1 * v2
                        if nv == 0:
                            out_p.pop(key, None)
                        else:
                            out_p[key] = nv
                env[name] = out_p
            else:
                raise AssertionError(f"Unexpected op: {op}")
        elif ln.startswith("out ["):
            names = [x.strip() for x in ln[5:].rstrip("];").split(",")]
            outs = [env[n] for n in names]
    return outs, muls


class TestChallengeGenerators(unittest.TestCase):
    def test_all_7_generators_deterministic_valid_and_headroom(self) -> None:
        required_meta = (
            "generator_id",
            "generator_version",
            "generator_digest",
            "difficulty_tier",
            "discovery_level",
            "contract_classification",
            "executable_scope_note",
            "held_out_confirmation_envelope",
        )
        for idx, (gen_name, gen_fn) in enumerate(GENERATOR_REGISTRY.items(), start=1):
            p1 = gen_fn(race_id=f"Z{idx:02d}", seed=4242 + idx)
            p2 = gen_fn(race_id=f"Z{idx:02d}", seed=4242 + idx)
            p_diff = gen_fn(race_id=f"Z{idx:02d}", seed=9999 + idx)
            # Determinism & digest sensitivity.
            self.assertEqual(p1.generator_digest, p2.generator_digest, gen_name)
            self.assertEqual(len(p1.generator_digest), 64)
            if gen_name == "LinearTransformGenerator":
                self.assertNotEqual(p1.generator_digest, p_diff.generator_digest)
            cj = p1.to_cases_json()
            for key in required_meta:
                self.assertIn(key, cj, f"{gen_name} missing {key}")
            for c in p1.cases:
                self.assertLess(c.reference_cost, c.baseline_cost, f"{gen_name}/{c.case_id}")
                # Verify generated .sbean headers parse cleanly via real sbean parser.
                b_doc = parse_sbean(c.baseline_sbean)
                r_doc = parse_sbean(c.reference_sbean)
                self.assertEqual(b_doc.header.version, 2)
                self.assertEqual(r_doc.header.version, 2)
                self.assertEqual(b_doc.header.case, c.case_id)
                self.assertEqual(r_doc.header.case, c.case_id)

        # Verify LinearTransformGenerator exact matrix_W polynomial equality.
        lin = generate_linear_transform_package(race_id="Z90", seed=1234)
        for c in lin.cases:
            bp, _ = _eval_arith_sbean_polys(c.baseline_sbean)
            rp, _ = _eval_arith_sbean_polys(c.reference_sbean)
            target = [{(j,): val for j, val in enumerate(row) if val != 0} for row in c.spec_data["matrix_W"]]
            self.assertEqual(bp, target)
            self.assertEqual(rp, target)

    def test_h07_v2_successor_exact_gauss_algebra_and_lean_budget(self) -> None:
        pkg = generate_h07_v2_successor()
        self.assertEqual(pkg.race_id, "H07")
        self.assertEqual(pkg.spec_version, 2)
        self.assertIn(pkg.difficulty_tier, (3, 4))
        self.assertEqual(len(pkg.cases), 3)
        for c in pkg.cases:
            self.assertLessEqual(c.spec_data["num_inputs"], 16)
            base_ops = sum(1 for ln in c.baseline_sbean.splitlines() if ln.strip().startswith("node "))
            ref_ops = sum(1 for ln in c.reference_sbean.splitlines() if ln.strip().startswith("node "))
            self.assertLessEqual(base_ops, 100)
            self.assertLessEqual(ref_ops, 100)
            target = [
                {tuple(mon): coeff for mon, coeff in poly}
                for poly in c.spec_data["target_polys"]
            ]
            bp, bm = _eval_arith_sbean_polys(c.baseline_sbean)
            rp, rm = _eval_arith_sbean_polys(c.reference_sbean)
            self.assertEqual(bp, target, c.case_id)
            self.assertEqual(rp, target, c.case_id)
            self.assertEqual(bm, c.baseline_cost)
            self.assertEqual(rm, c.reference_cost)
            self.assertLess(rm, bm)

        with tempfile.TemporaryDirectory() as td:
            out_dir = write_generated_package(pkg, Path(td) / "H07" / "v2")
            for rel in (
                "cases.json",
                "challenge.toml",
                "baseline.sbean",
                "reference.sbean",
                "README.md",
                "examples/reference_H07-1.sbean",
                "baselines/baseline_H07-1.sbean",
            ):
                self.assertTrue((out_dir / rel).is_file(), rel)

    def test_replenishment_staging_only_non_dup_and_no_open_races_mutation(self) -> None:
        open_races_path = REPO_ROOT / "challenges" / "open_races.json"
        before_bytes = open_races_path.read_bytes()

        h07_v2 = generate_h07_v2_successor(seed=20260700)
        dup_fp = _package_fingerprint(h07_v2)
        sat = {
            "races": [
                {"race_id": "H07", "spec_version": 1, "checker_family": "ArithmeticCircuit", "status_flags": ["PROVEN_OPTIMAL"], "difficulty_tier": 2},
                {"race_id": "O02", "spec_version": 1, "checker_family": "BitwiseCircuit", "status_flags": ["VERIFIER_LIMITED"], "difficulty_tier": 3},
                {"race_id": "H08", "spec_version": 1, "checker_family": "TropicalCircuit", "status_flags": ["SEARCH_PLATEAU"], "difficulty_tier": 2},
            ],
            "inventory_health": {"tier_distribution": {"1": 2, "2": 10, "3": 4, "4": 2}},
        }
        triggers = detect_replenishment_triggers(sat)
        reasons = {t["reason"] for t in triggers}
        self.assertTrue({"formally_closed", "verifier_limited", "search_plateau", "tier_1_shortage", "tier_3_4_shortage"} <= reasons)

        with tempfile.TemporaryDirectory() as td:
            # First run skips H07 v2 because its exact fingerprint is already in equivalence_registry.
            rep_dup = run_replenishment_staging(
                saturation_registry=sat,
                equivalence_registry={"equivalence_groups": [{"fingerprint": dup_fp}]},
                staging_dir=Path(td) / "staged_dup",
                base_seed=20260700,
                max_staged=5,
            )
            self.assertFalse(rep_dup["auto_activated"])
            self.assertEqual(rep_dup["skipped_duplicate_count"], 1)
            self.assertGreaterEqual(rep_dup["staged_count"], 2)

            # Second run stages H07 v2 cleanly and emits replenishment_report.json.
            rep = run_replenishment_staging(
                saturation_registry=sat,
                equivalence_registry={"equivalence_groups": []},
                staging_dir=Path(td) / "staged",
                base_seed=20260700,
                max_staged=5,
            )
            self.assertFalse(rep["auto_activated"])
            self.assertTrue((Path(td) / "staged" / "H07" / "v2" / "cases.json").is_file())
            report_doc = json.loads((Path(td) / "staged" / "replenishment_report.json").read_text(encoding="utf-8"))
            self.assertEqual(report_doc["schema_version"], "rtz-replenishment-report-v1")
            self.assertFalse(report_doc["auto_activated"])

        # Hard invariant: challenges/open_races.json untouched byte-for-byte!
        self.assertEqual(open_races_path.read_bytes(), before_bytes)

    def test_h07_v2_digest_preserved_and_randomized_bilinear_exact_unique(self) -> None:
        from tools.challenge_generator import (
            generate_bilinear_arith_package,
            generate_h07_v3_successor,
        )

        h07_v2 = generate_h07_v2_successor()
        self.assertEqual(
            h07_v2.generator_digest,
            "d1f378a26568b488ab5f0364d8bce0a0c8292926359e4957f45e7a14c808caa4",
        )
        # Default BilinearArithGenerator now emits coupled open-frontier matmul tensors.
        canon = generate_bilinear_arith_package(race_id="M09", spec_version=1, seed=777)
        self.assertEqual(canon.parameters["mode"], "matmul_tensor")
        self.assertEqual(
            [(c.baseline_cost, c.reference_cost) for c in canon.cases],
            [(32, 21), (27, 23), (32, 28)],
        )
        h07_v3 = generate_h07_v3_successor()
        self.assertEqual(h07_v3.race_id, "H07")
        self.assertEqual(h07_v3.spec_version, 3)
        self.assertEqual(h07_v3.difficulty_tier, 4)

        p1 = generate_bilinear_arith_package(race_id="T01", spec_version=2, seed=111, randomize_blocks=True)
        p2 = generate_bilinear_arith_package(race_id="T02", spec_version=2, seed=222, randomize_blocks=True)
        g1 = generate_bilinear_arith_package(
            race_id="G01", spec_version=2, seed=111, mode="coupled_gauss", randomize_blocks=True
        )
        self.assertNotEqual(_package_fingerprint(p1), _package_fingerprint(p2))
        self.assertNotEqual(_package_fingerprint(canon), _package_fingerprint(p1))
        self.assertNotEqual(_package_fingerprint(canon), _package_fingerprint(h07_v3))
        for pkg in (canon, h07_v3, p1, p2, g1):
            for c in pkg.cases:
                self.assertLessEqual(c.spec_data["num_inputs"], 24)
                base_ops = sum(1 for ln in c.baseline_sbean.splitlines() if ln.strip().startswith("node "))
                ref_ops = sum(1 for ln in c.reference_sbean.splitlines() if ln.strip().startswith("node "))
                self.assertLessEqual(base_ops, 160, c.case_id)
                self.assertLessEqual(ref_ops, 160, c.case_id)
                self.assertEqual(parse_sbean(c.baseline_sbean).header.case, c.case_id)
                self.assertEqual(parse_sbean(c.reference_sbean).header.case, c.case_id)
                target = [{tuple(mon): coeff for mon, coeff in poly} for poly in c.spec_data["target_polys"]]
                bp, bm = _eval_arith_sbean_polys(c.baseline_sbean)
                rp, rm = _eval_arith_sbean_polys(c.reference_sbean)
                self.assertEqual(bp, target, c.case_id)
                self.assertEqual(rp, target, c.case_id)
                self.assertEqual(bm, c.baseline_cost)
                self.assertEqual(rm, c.reference_cost)
                self.assertLess(rm, bm)

    def test_replenishment_real_schema_cli_partial_closure_and_unsupported_family(self) -> None:
        sat = {
            "races": {
                "S02": {
                    "race_id": "S02",
                    "spec_version": 1,
                    "checker_family": "ArithmeticCircuit",
                    "alg_submode": "linear",
                    "case_ids": ["S02-1"],
                    "status_flags": ["PROVEN_OPTIMAL"],
                },
                "H08": {
                    "race_id": "H08",
                    "spec_version": 1,
                    "checker_family": "ArithmeticCircuit",
                    "alg_submode": "arith",
                    "case_ids": ["H08-1"],
                    "status_flags": ["OPEN", "PROVEN_OPTIMAL"],
                },
                "O02": {
                    "race_id": "O02",
                    "spec_version": 1,
                    "checker_family": "ComparatorNetwork",
                    "alg_submode": "topk",
                    "case_ids": ["O02-1"],
                    "status_flags": ["OPEN", "VERIFIER_LIMITED"],
                },
            },
            "cases": {
                "S02-1": {"difficulty_tier": 3},
                "H08-1": {"difficulty_tier": 2},
                "O02-1": {"difficulty_tier": 4},
            },
            "inventory_health": {
                "tier_distribution": {"tier_1": 10, "tier_2": 10, "tier_3": 10, "tier_4": 10}
            },
        }
        triggers = detect_replenishment_triggers(sat)
        self.assertEqual([t["race_id"] for t in triggers], ["S02", "O02"])
        self.assertEqual(triggers[0]["target_tier"], 4)
        self.assertEqual(triggers[0]["alg_submode"], "linear")

        from tools.replenishment import main as repl_main

        with tempfile.TemporaryDirectory() as td:
            sat_p = Path(td) / "sat.json"
            eq_p = Path(td) / "eq.json"
            out_p = Path(td) / "staged"
            sat_p.write_text(json.dumps(sat), encoding="utf-8")
            eq_p.write_text(
                json.dumps({"equivalence_groups": [{"canonical_core_sha256": "a" * 64}]}),
                encoding="utf-8",
            )
            rc = repl_main(
                [
                    "--stage",
                    "--saturation",
                    str(sat_p),
                    "--equivalence",
                    str(eq_p),
                    "--staging-dir",
                    str(out_p),
                ]
            )
            self.assertEqual(rc, 0)
            rep = json.loads((out_p / "replenishment_report.json").read_text(encoding="utf-8"))
            self.assertFalse(rep["auto_activated"])
            self.assertEqual(rep["staged_count"], 1)
            self.assertEqual(rep["staged"][0]["generator_id"], "LinearTransformGenerator")
            self.assertEqual(rep["skipped_unsupported_count"], 1)
            self.assertEqual(rep["skipped_unsupported"][0]["race_id"], "O02")
            self.assertIn("tier_4", rep["tier_balance_projected"])
            self.assertNotIn("4", rep["tier_balance_projected"])


if __name__ == "__main__":
    unittest.main()
