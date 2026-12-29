# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end tests for optimiser and federated benchmark evidence `rtz` CLI commands."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from datetime import datetime, timedelta, timezone
from bench import federation as fed
from bench import scenarios as bench_scenarios
from optimisers import obean as opt_obean
from transparency import cli


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli.main(argv)
    return rc, json.loads(buf.getvalue())


def _build_operator_record(tmp: Path, login: str, user_id: int, org_id: str) -> tuple[dict, dict]:
    from transparency.signing import (
        ALG_ED25519,
        ALG_ML_DSA_65,
        generate_ed25519_keypair,
        generate_ml_dsa_65_keypair,
    )

    ed_priv, ed_pub = generate_ed25519_keypair(tmp, f"{login}-{user_id}-ed")
    pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, f"{login}-{user_id}-pq")
    record = {
        "schema_version": fed.OPERATOR_SCHEMA_VERSION,
        "operator_id": {"github_login": login, "github_user_id": user_id},
        "organisation_id": org_id,
        "affiliation_group": org_id,
        "public_keys": [
            {
                "key_id": f"{login}:ed25519-1",
                "scheme": ALG_ED25519,
                "public_key_pem_or_b64": ed_pub.read_text(encoding="utf-8"),
                "status": "active",
            },
            {
                "key_id": f"{login}:mldsa65-1",
                "scheme": ALG_ML_DSA_65,
                "public_key_pem_or_b64": pq_pub.read_text(encoding="utf-8"),
                "status": "active",
            },
        ],
        "hardware_capabilities": [
            {
                "device_class": "H100-SXM5-80GB",
                "arch": "sm_90",
                "memory_gb": 80.0,
                "supported_precisions": ["bf16", "fp32"],
            }
        ],
        "local_acceptance_policy": {
            "allowed_races": ["A01", "M01", "M02"],
            "max_job_seconds": 900,
            "max_jobs_per_day": 8,
            "max_spend_usd": 0,
        },
        "availability": "online_opt_in",
        "protocol_version": fed.FEDERATED_PROTOCOL_VERSION,
        "isolation_attestation_summary": {
            "dedicated_host": True,
            "network_disabled": True,
            "secrets_absent": True,
            "personal_mounts_absent": True,
            "self_hosted_github_runner": False,
            "local_emergency_stop_configured": True,
        },
    }
    op_ctx = {
        "operator_id": f"{login}:{user_id}",
        "user_id": user_id,
        "org_id": org_id,
        "ed_priv": ed_priv,
        "ed_key_id": f"{login}:ed25519-1",
        "pq_priv": pq_priv,
        "pq_key_id": f"{login}:mldsa65-1",
        "device_class": "H100-SXM5-80GB",
        "arch": "sm_90",
        "memory_gb": 80.0,
    }
    return record, op_ctx


class TestOptimiserCLI(unittest.TestCase):
    def test_optimise_m03_n03_obean_and_unsupported(self) -> None:
        rc_m03, rep_m03 = _run_cli([
            "optimise", "--race", "M03", "--engine", "simulated_annealing",
            "--budget", "12", "--seed", "1", "--json",
        ])
        self.assertEqual(rc_m03, 0)
        self.assertEqual(rep_m03["status"], "completed")
        self.assertEqual(rep_m03["race"], "M03")
        self.assertFalse(rep_m03["auto_submitted"])

        rc_n03, rep_n03 = _run_cli([
            "optimise", "--race", "N03", "--engine", "obean_metropolis_v1",
            "--budget", "12", "--seed", "2", "--json",
        ])
        self.assertEqual(rc_n03, 0)
        self.assertEqual(rep_n03["engine"], "obean_metropolis_v1")

        with tempfile.TemporaryDirectory(prefix="rtz_obean_") as td:
            ob_path = Path(td) / "custom_metro.obean"
            ob_path.write_text(opt_obean.BUILTIN_OBEAN_PROGRAMS["obean_metropolis_v1"], encoding="utf-8")
            rc_f, rep_f = _run_cli([
                "optimise", "--race", "sphere_dev_d4", "--engine", str(ob_path),
                "--budget", "10", "--seed", "3", "--json",
            ])
            self.assertEqual(rc_f, 0)
            self.assertEqual(rep_f["engine"], "custom_metro")

        rc_u, rep_u = _run_cli(["optimise", "--race", "F01", "--json"])
        self.assertEqual(rc_u, 1)
        self.assertEqual(rep_u["status"], "unsupported")

    def test_benchmark_and_compare_optimisers(self) -> None:
        rc_b, rep_b = _run_cli([
            "benchmark-optimiser", "simulated_annealing",
            "--split", "dev", "--budget", "6", "--seeds", "1,2", "--json",
        ])
        self.assertEqual(rc_b, 0)
        self.assertEqual(rep_b["status"], "completed")
        self.assertEqual(rep_b["split"], "dev")
        self.assertIn("aggregate", rep_b["report"])

        rc_c, rep_c = _run_cli([
            "compare-optimisers", "uniform_random", "simulated_annealing",
            "--split", "dev", "--budget", "6", "--seeds", "1,2", "--json",
        ])
        self.assertEqual(rc_c, 0)
        self.assertEqual(rep_c["status"], "completed")
        self.assertIn("eval_count_track", rep_c["tracks"])
        self.assertIn("wall_clock_track", rep_c["tracks"])
        self.assertIn("uniform_random", rep_c["tracks"]["eval_count_track"])
        self.assertIn("simulated_annealing", rep_c["tracks"]["wall_clock_track"])
        self.assertIn("simulated_annealing_vs_uniform_random", rep_c["paired_deltas"])

    def test_evolve_and_discover_optimiser_in_temp_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_evo_") as td:
            evo_dir = Path(td) / "evo"
            rc_e, rep_e = _run_cli([
                "evolve-optimiser",
                "--parent", "obean_metropolis_v1",
                "--generations", "1",
                "--candidates", "2",
                "--budget", "5",
                "--seed", "7",
                "--out-dir", str(evo_dir),
                "--json",
            ])
            self.assertEqual(rc_e, 0)
            self.assertTrue(rep_e["research_archive_only"])
            self.assertFalse(rep_e["auto_deployed"])
            self.assertTrue((evo_dir / "archive_head.json").is_file())

            disc_dir = Path(td) / "disc"
            rc_d, rep_d = _run_cli([
                "discover-optimiser",
                "--time", "2m",
                "--generations", "1",
                "--candidates", "2",
                "--budget", "5",
                "--seed", "8",
                "--out-dir", str(disc_dir),
                "--json",
            ])
            self.assertEqual(rc_d, 0)
            self.assertTrue(rep_d["research_archive_only"])
            self.assertFalse(rep_d["auto_deployed"])
            self.assertEqual(rep_d["parent_id"], "obean_metropolis_v1")

    def test_verify_bench_distinguishes_signature_integrity_vs_t0_t1(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_vb_") as td:
            tmp = Path(td)
            rec_a, op_a = _build_operator_record(tmp, "alice-op", 10101, "org-alpha")
            reg_path = tmp / "registry.json"
            reg_path.write_text(json.dumps({"operators": [rec_a]}), encoding="utf-8")

            now = datetime.now(timezone.utc)
            created_utc = (now - timedelta(minutes=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
            expires_utc = (now + timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
            base = [10.0 + (i % 3) * 0.05 for i in range(30)]
            cand = [b / 1.25 for b in base]
            receipt = fed.create_federated_receipt(
                receipt_id="rcpt-001",
                race_id="A01",
                candidate_sha256="a" * 64,
                spec_version=1,
                spec_sha256="b" * 64,
                verification_evidence_sha256="c" * 64,
                artifact_sha256="d" * 64,
                compiler_and_dependency_versions={"pytorch": "2.6.0", "cuda": "12.6", "bean": "0.5.3"},
                hardware_characteristics={
                    "device_class": op_a["device_class"],
                    "gpu_model": op_a["device_class"],
                    "arch": op_a["arch"],
                    "memory_gb": op_a["memory_gb"],
                    "memory_config": "80GB",
                    "driver_version": "550.90.07",
                    "driver": "550.90.07",
                    "runtime": "cuda-12.6",
                    "compiler": "bean-0.5.3",
                    "power_clock_policy": "locked_default",
                },
                precision="bf16",
                reference_impl_id="torch.sdpa+bwd",
                reference_impl_sha256="6" * 64,
                workload_definition={
                    "suite_id": "a01-causal-sdpa-bf16-v1",
                    "shape_cases": ["A01-1", "A01-2", "A01-3", "A01-4", "A01-5", "A01-6"],
                    "layout": "contiguous_bhsd",
                    "backend": "cuda_strict",
                    "input_seed": 100101,
                    "includes_backward": True,
                },
                baseline_ms=base,
                candidate_ms=cand,
                ci_low=1.23,
                ci_high=1.27,
                correctness_passed=True,
                gradients_passed=True,
                operator_id=op_a["operator_id"],
                created_utc=created_utc,
                expires_utc=expires_utc,
                key_id=op_a["ed_key_id"],
                private_key_path=op_a["ed_priv"],
                signature_scheme="hybrid-ed25519-ml-dsa-65",
                pq_private_key_path=op_a["pq_priv"],
                pq_key_id=op_a["pq_key_id"],
                work_cost_baseline=147_456,
                work_cost_candidate=143_360,
                proof_verified_reduction=True,
            )
            receipt_path = tmp / "receipt.json"
            receipt_path.write_text(json.dumps(receipt), encoding="utf-8")

            # 0. Expired scenario receipt fails closed cleanly.
            expired_receipt = bench_scenarios._sign_receipt(op_a, "rcpt-exp", speedup=1.25)
            exp_path = tmp / "expired_receipt.json"
            exp_path.write_text(json.dumps(expired_receipt), encoding="utf-8")
            rc_exp, rep_exp = _run_cli(["verify-bench", str(exp_path), "--registry", str(reg_path), "--json"])
            self.assertEqual(rc_exp, 1)
            self.assertFalse(rep_exp["signature_integrity_valid"])

            # 1. No registry -> fails closed at T0.
            rc_nr, rep_nr = _run_cli(["verify-bench", str(receipt_path), "--json"])
            self.assertEqual(rc_nr, 1)
            self.assertEqual(rep_nr["status"], "unverified_no_registry")
            self.assertFalse(rep_nr["signature_integrity_valid"])
            self.assertEqual(rep_nr["evidence_level"], "T0")
            self.assertTrue(rep_nr["recalculated_samples"])

            # 2. Contributor self-measurement -> valid signature BUT still T0!
            self_bundle = {
                "receipts": [receipt],
                "contributor_user_id": 10101,
            }
            self_path = tmp / "self_bundle.json"
            self_path.write_text(json.dumps(self_bundle), encoding="utf-8")
            rc_self, rep_self = _run_cli([
                "verify-bench", str(self_path), "--registry", str(reg_path), "--json",
            ])
            self.assertEqual(rc_self, 0)
            self.assertTrue(rep_self["signature_integrity_valid"])
            self.assertEqual(rep_self["evidence_level"], "T0")

            # 3. Independent operator -> valid signature AND T1!
            rc_ind, rep_ind = _run_cli([
                "verify-bench", str(receipt_path), "--registry", str(reg_path), "--json",
            ])
            self.assertEqual(rc_ind, 0)
            self.assertTrue(rep_ind["signature_integrity_valid"])
            self.assertEqual(rep_ind["evidence_level"], "T1")
            self.assertIn("recalculated_samples", rep_ind)

            # 4. Tampered raw sample -> signature invalid & fails closed!
            bad = json.loads(json.dumps(receipt))
            bad["raw_measurement_samples_ms"]["candidate_ms"][0] = 0.01
            bad_path = tmp / "tampered_receipt.json"
            bad_path.write_text(json.dumps(bad), encoding="utf-8")
            rc_bad, rep_bad = _run_cli([
                "verify-bench", str(bad_path), "--registry", str(reg_path), "--json",
            ])
            self.assertEqual(rc_bad, 1)
            self.assertFalse(rep_bad["signature_integrity_valid"])

    def test_verify_discovery_backward_compat_and_t0_enrichment(self) -> None:
        rc, rep = _run_cli(["verify", "RTZ-000184", "--json"])
        self.assertEqual(rc, 1)
        self.assertEqual(rep["command"], "verify")
        self.assertEqual(rep["discovery_id"], "RTZ-000184")
        self.assertEqual(rep["status"], "not_found")

        rc2, rep2 = _run_cli(["verify", "RTZ-000184", "--offline", "--json"])
        self.assertEqual(rc2, 1)
        self.assertEqual(rep2["status"], "not_found")

    def test_challenge_cli_subcommands(self) -> None:
        # 1. list (+ maturity filter)
        rc_l, rep_l = _run_cli(["challenge", "list", "--json"])
        self.assertEqual(rc_l, 0)
        self.assertGreaterEqual(rep_l["count"], 5)
        ids = {p["race_id"] for p in rep_l["packages"]}
        self.assertIn("M03", ids)

        rc_l3, rep_l3 = _run_cli(["challenge", "list", "--maturity", "3", "--json"])
        self.assertEqual(rc_l3, 0)
        self.assertTrue(any(p["race_id"] == "M03" for p in rep_l3["packages"]))
        self.assertTrue(all(p["live_maturity_level"] == 3 for p in rep_l3["packages"]))

        # 2. show M03 & validate M03
        rc_s, rep_s = _run_cli(["challenge", "show", "M03", "--json"])
        self.assertEqual(rc_s, 0)
        self.assertEqual(rep_s["metadata"]["race_id"], "M03")

        rc_val, rep_val = _run_cli(["challenge", "validate", "M03", "--json"])
        self.assertEqual(rc_val, 0)
        self.assertEqual(rep_val["status"], "passed")

        # 3. reference M03, baseline M03, incumbent M03
        buf_ref = io.StringIO()
        with contextlib.redirect_stdout(buf_ref):
            rc_ref = cli.main(["challenge", "reference", "M03"])
        self.assertEqual(rc_ref, 0)
        self.assertIn("#@sbean version=1", buf_ref.getvalue())

        buf_base = io.StringIO()
        with contextlib.redirect_stdout(buf_base):
            rc_base = cli.main(["challenge", "baseline", "M03"])
        self.assertEqual(rc_base, 0)
        self.assertIn("#@sbean version=1", buf_base.getvalue())

        buf_inc = io.StringIO()
        with contextlib.redirect_stdout(buf_inc):
            rc_inc = cli.main(["challenge", "incumbent", "M03"])
        self.assertEqual(rc_inc, 0)
        self.assertIn("No accepted competitive incumbent yet; race remains draft.", buf_inc.getvalue())

        # 4. reference M05 (still-draft family) honest non-zero exit
        err_m05 = io.StringIO()
        with contextlib.redirect_stderr(err_m05):
            rc_m05 = cli.main(["challenge", "reference", "M05"])
        self.assertEqual(rc_m05, 1)

        # 5. verify M03 --replay-lean
        rc_ver, rep_ver = _run_cli(["challenge", "verify", "M03", "--replay-lean", "--json"])
        self.assertEqual(rc_ver, 0)
        self.assertEqual(rep_ver["status"], "passed")
        self.assertGreaterEqual(rep_ver["sbean_checked_count"], 2)

        # 6. init M05 (zero fake .sbean/.lean files!) & export M03 (+ manifest.sha256)
        with tempfile.TemporaryDirectory(prefix="rtz_ch_") as td:
            init_out = Path(td) / "scaffold"
            rc_i, rep_i = _run_cli(["challenge", "init", "M05", "--out-dir", str(init_out), "--json"])
            self.assertEqual(rc_i, 0)
            pkg_dir = Path(rep_i["path"])
            self.assertTrue((pkg_dir / "challenge.toml").is_file())
            self.assertEqual(list(pkg_dir.rglob("*.sbean")), [])
            self.assertEqual(list(pkg_dir.rglob("*.lean")), [])

            exp_out = Path(td) / "export"
            rc_e, rep_e = _run_cli(["challenge", "export", "M03", "--out-dir", str(exp_out), "--json"])
            self.assertEqual(rc_e, 0)
            exp_dir = Path(rep_e.get("export_dir") or next(exp_out.iterdir()))
            self.assertTrue((exp_dir / "manifest.sha256").is_file())


if __name__ == "__main__":
    unittest.main()
