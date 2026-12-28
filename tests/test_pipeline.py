# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end tests for race-specific semantic verifiers and 10-dimension pipeline."""

from __future__ import annotations

import copy
import hashlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import pipeline, semantic  # noqa: E402
from checkers.bean import sbean  # noqa: E402
from security import sandbox  # noqa: E402
from transparency import cas, cli, log, signing  # noqa: E402

REGISTRY_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
CORPUS_DIR = REPO_ROOT / "challenges" / "corpus" / "sbean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _load_tutorial(tut_id: str) -> dict:
    data = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    for t in data["tutorials"]:
        if t["id"] == tut_id:
            return t
    raise KeyError(tut_id)


def _m03_prog_to_sbean(name: str, prog: dict, *, parent: str = "none") -> str:
    lines = [
        "#@sbean version=1",
        "#@kind bean",
        "#@race M03",
        "#@spec_version 1",
        f"#@parent {parent}",
        f"bean {name}(x: i32[B, 32]) -> (y: i32[B, 16]) {{",
        "  par p in 0..B {",
    ]
    for i in range(32):
        lines.append(f"    let x{i} = x[p, {i}]")
    reg_name: dict[int, str] = {i: f"x{i}" for i in range(32)}
    for idx, (op, left, right) in enumerate(prog["ops"]):
        sym = "+" if op == "add" else "-"
        tname = f"t{idx}"
        lines.append(f"    let {tname} = {reg_name[left]} {sym} {reg_name[right]}")
        reg_name[32 + idx] = tname
    for oi, ri in enumerate(prog["out"]):
        lines.append(f"    y[p, {oi}] := {reg_name[ri]}")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = cli.main(argv)
    return rc, buf.getvalue()


class TestSemanticVerifiers(unittest.TestCase):
    """Race-specific semantic checks backed by pinned Lean 4.14.0 kernels."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.m03 = _load_tutorial("demo-ternary")
        cls.n03 = _load_tutorial("demo-spmv")
        cls.m03_baseline_sbean = _m03_prog_to_sbean("m03_baseline_80ops", cls.m03["baseline"])
        cls.m03_candidate_sbean = _m03_prog_to_sbean(
            "m03_candidate_48ops", cls.m03["example"], parent="m03_baseline_80ops"
        )
        wrong_prog = copy.deepcopy(cls.m03["example"])
        wrong_prog["out"][0] = 0
        cls.m03_wrong_math_sbean = _m03_prog_to_sbean("m03_wrong_math", wrong_prog)

    def test_m03_baseline_80ops_proved_in_lean(self) -> None:
        res = semantic.verify_m03_sbean_semantics(self.m03_baseline_sbean, replay_lean=True)
        self.assertEqual(res.status, "proved", res.detail)
        self.assertTrue(res.math_ok)
        self.assertEqual(res.derived_cost, 80)
        self.assertEqual(res.theorem, "RaceToZero.M03.checkM03_sound")
        self.assertTrue(set(res.axioms).issubset(ALLOWED_AXIOMS), res.axioms)
        self.assertEqual(res.gradient_status, "not_applicable")
        self.assertIn("4.14.0", res.lean_version or "")

    def test_m03_candidate_48ops_proved_in_lean(self) -> None:
        res = semantic.verify_m03_sbean_semantics(self.m03_candidate_sbean, replay_lean=True)
        self.assertEqual(res.status, "proved", res.detail)
        self.assertTrue(res.math_ok)
        self.assertEqual(res.derived_cost, 48)
        self.assertTrue(set(res.axioms).issubset(ALLOWED_AXIOMS), res.axioms)

    def test_m03_wrong_math_rejected_in_lean(self) -> None:
        res = semantic.verify_m03_sbean_semantics(self.m03_wrong_math_sbean, replay_lean=True)
        self.assertEqual(res.status, "failed")
        self.assertFalse(res.math_ok)
        self.assertIsNone(res.derived_cost)
        self.assertIn("output 0", res.detail.lower())

    def test_m03_fallback_parser_matches_bean_ast(self) -> None:
        doc = sbean.parse_sbean(self.m03_candidate_sbean)
        fb_prog, fb_mode, _ = semantic._extract_m03_with_fallback_parser(doc.body)
        self.assertEqual(fb_mode, "stdlib_fallback_parser")
        self.assertEqual(fb_prog, self.m03["example"])

    def test_n03_semantics_positive_and_negative(self) -> None:
        r_base = semantic.verify_n03_semantics(self.n03["baseline"], replay_lean=True)
        self.assertEqual(r_base.status, "proved", r_base.detail)
        self.assertEqual(r_base.derived_cost, 21)

        r_ex = semantic.verify_n03_semantics(self.n03["example"], replay_lean=True)
        self.assertEqual(r_ex.status, "proved", r_ex.detail)
        self.assertEqual(r_ex.derived_cost, 12)

        r_bad = semantic.verify_n03_semantics([0, 1, 2, 3, 4, 5, 6, 6], replay_lean=True)
        self.assertEqual(r_bad.status, "failed")
        self.assertFalse(r_bad.math_ok)

    def test_a01_copy_fixture_rejected_and_obligations_listed(self) -> None:
        tile_plan = {
            "race_id": "demo-causal",
            "spec_version": 1,
            "parent_id": None,
            "plan": {"heights": [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32]},
        }
        res = semantic.verify_a01_semantics(
            sbean.SAMPLE_SBEAN_CBEAN, replay_lean=True, tile_plan=tile_plan
        )
        self.assertEqual(res.status, "failed")
        self.assertFalse(res.math_ok)
        self.assertEqual(res.gradient_status, "failed")
        self.assertIn("r2z_safe_pair", res.detail)
        # Tile-plan proof is strictly separated and still verifiable on its own!
        self.assertIsNotNone(res.tile_plan_result)
        self.assertTrue(res.tile_plan_result["accepted"])
        self.assertEqual(res.tile_plan_result["cost"], 143360)
        for obligation in semantic.A01_UNPROVED_OBLIGATIONS:
            self.assertIn(obligation, res.unproved_obligations)

    def test_unknown_family_fails_closed_unimplemented(self) -> None:
        res = semantic.verify_race_semantics("Z99", sbean.SAMPLE_SBEAN_BEAN, replay_lean=True)
        self.assertEqual(res.status, "unimplemented")
        self.assertFalse(res.math_ok)


class TestTenDimensionPipeline(unittest.TestCase):
    """End-to-end 10-dimension pipeline, CLI, and hybrid-signed transparency log."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_pipe_")
        self.td = pathlib.Path(self.tmp.name)
        self.m03 = _load_tutorial("demo-ternary")

        # Reuse Agent 6 corpus files when present; otherwise write exact equivalents to temp dir.
        self.baseline_path = self._load_or_write(
            "m03_baseline_80ops.sbean",
            _m03_prog_to_sbean("m03_baseline_80ops", self.m03["baseline"]),
        )
        self.candidate_path = self._load_or_write(
            "m03_candidate_48ops.sbean",
            _m03_prog_to_sbean("m03_candidate_48ops", self.m03["example"], parent="m03_baseline_80ops"),
        )
        wrong_prog = copy.deepcopy(self.m03["example"])
        wrong_prog["out"][0] = 0
        self.wrong_path = self._load_or_write(
            "m03_wrong_math_valid_sbean.sbean",
            _m03_prog_to_sbean("m03_wrong_math_valid_sbean", wrong_prog),
        )
        self.a01_copy_path = self._load_or_write(
            "a01_parser_fixture_copy.sbean",
            sbean.SAMPLE_SBEAN_CBEAN,
        )

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _load_or_write(self, filename: str, fallback_text: str) -> pathlib.Path:
        corpus_candidate = CORPUS_DIR / filename
        if corpus_candidate.is_file():
            return corpus_candidate
        p = self.td / filename
        p.write_text(fallback_text, encoding="utf-8")
        return p

    def test_no_collapsed_verified_flag_and_all_10_dimensions_present(self) -> None:
        res = pipeline.run_sbean_pipeline(self.a01_copy_path, replay_lean=True)
        self.assertNotIn("verified", res)
        self.assertNotEqual(res["status"], "VERIFIED")
        self.assertEqual(tuple(res["dimensions"].keys()), pipeline.TEN_DIMENSIONS)
        self.assertEqual(len(res["dimensions"]), 10)
        for dim in res["dimensions"].values():
            self.assertEqual(set(dim.keys()), {"status", "label", "method", "evidence", "detail"})
            self.assertIn(dim["status"], pipeline.ALLOWED_DIMENSION_STATUSES)

    def test_a01_copy_fixture_passes_format_safety_but_fails_math_and_grad(self) -> None:
        res = pipeline.run_sbean_pipeline(self.a01_copy_path, replay_lean=True)
        dims = res["dimensions"]
        self.assertEqual(dims["format_and_syntax"]["status"], "passed")
        self.assertEqual(dims["structural_safety"]["status"], "passed")
        self.assertEqual(dims["resource_boundedness"]["status"], "passed")
        self.assertEqual(dims["mathematical_correctness"]["status"], "failed")
        self.assertEqual(dims["gradient_correctness"]["status"], "failed")
        self.assertEqual(dims["empirical_performance"]["status"], "pending")
        self.assertEqual(dims["independent_reproduction"]["status"], "pending")
        self.assertFalse(res["eligible_for_record"])

        # CLI exits non-zero and prints plain-language checklist.
        rc, out = _run_cli(["verify-sbean", str(self.a01_copy_path)])
        self.assertEqual(rc, 1)
        self.assertIn("✓ Format validated", out)
        self.assertIn("✗ Mathematical correctness failed", out)
        self.assertIn("○ GPU benchmark pending", out)

    def test_m03_pipeline_end_to_end_and_hybrid_transparency_receipt(self) -> None:
        from challenges.contracts import DEFAULT_RESOURCE_LIMITS

        r_base = pipeline.run_sbean_pipeline(self.baseline_path, replay_lean=True)
        r_cand = pipeline.run_sbean_pipeline(
            self.candidate_path, incumbent_cost=80, replay_lean=True
        )
        r_wrong = pipeline.run_sbean_pipeline(
            self.wrong_path, incumbent_cost=80, replay_lean=True
        )

        self.assertGreaterEqual(DEFAULT_RESOURCE_LIMITS["max_ast_nodes"], 600)
        self.assertEqual(r_base["dimensions"]["mathematical_correctness"]["status"], "proved")
        self.assertEqual(r_base["derived_cost"], 80)
        self.assertTrue(r_base["eligible_for_record"])

        self.assertEqual(r_cand["dimensions"]["mathematical_correctness"]["status"], "proved")
        self.assertEqual(r_cand["derived_cost"], 48)
        self.assertTrue(r_cand["strict_reduction"])
        self.assertEqual(r_cand["savings_pct"], 40.0)
        self.assertTrue(r_cand["eligible_for_record"])
        self.assertEqual(r_cand["dimensions"]["empirical_performance"]["status"], "pending")
        self.assertEqual(r_cand["dimensions"]["independent_reproduction"]["status"], "pending")

        self.assertEqual(r_wrong["dimensions"]["format_and_syntax"]["status"], "passed")
        self.assertEqual(r_wrong["dimensions"]["structural_safety"]["status"], "passed")
        self.assertEqual(r_wrong["dimensions"]["resource_boundedness"]["status"], "passed")
        self.assertEqual(r_wrong["dimensions"]["mathematical_correctness"]["status"], "failed")
        self.assertFalse(r_wrong["eligible_for_record"])

        # CLI check on candidate.
        rc, out_txt = _run_cli([
            "verify-sbean", str(self.candidate_path), "--incumbent-cost", "80", "--replay-lean"
        ])
        self.assertEqual(rc, 0, out_txt)
        self.assertIn("✓ Format validated", out_txt)
        self.assertIn("✓ Mathematical correctness proved", out_txt)
        self.assertIn("○ GPU benchmark pending", out_txt)
        self.assertIn("○ Independent reproduction pending", out_txt)

        # Sign receipt with ephemeral keypair (hybrid Ed25519 + ML-DSA-65 when available),
        # append to temp hash-chained TransparencyLog, and verify chain + signature!
        ed_priv, ed_pub = signing.generate_ed25519_keypair(self.td, "pipe-ed-1")
        keys = [{
            "key_id": "pipe-ed-1",
            "algorithm": signing.ALG_ED25519,
            "roles": ["verifier"],
            "public_key_pem": ed_pub.read_text(encoding="utf-8"),
            "status": "active",
            "revoked_at_utc": None,
        }]
        signer_cfg: dict = {
            "algorithm": signing.ALG_ED25519,
            "private_key_path": ed_priv,
            "key_id": "pipe-ed-1",
        }
        if signing.supports_ml_dsa_65():
            pq_priv, pq_pub = signing.generate_ml_dsa_65_keypair(self.td, "pipe-pq-1")
            keys.append({
                "key_id": "pipe-pq-1",
                "algorithm": signing.ALG_ML_DSA_65,
                "roles": ["verifier"],
                "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                "status": "active",
                "revoked_at_utc": None,
            })
            signer_cfg.update({
                "algorithm": signing.ALG_HYBRID,
                "pq_private_key_path": pq_priv,
                "pq_key_id": "pipe-pq-1",
            })

        receipt = pipeline.emit_pipeline_receipt(
            r_cand,
            timestamp_utc="2026-12-28T14:40:00Z",
            signing_key_ref="pipe-ed-1",
            signer=signer_cfg,
        )
        keyring = {
            "schema_version": signing.KEYRING_SCHEMA_VERSION,
            "status": "test_ephemeral",
            "keys": keys,
        }
        ok_sig, sig_err = signing.verify_receipt_signature(receipt, keyring, "verifier")
        self.assertTrue(ok_sig, sig_err)

        store = cas.ContentStore(self.td)
        rec_sha = store.put_json(receipt)
        ledger = self.td / "pipe_ledger.jsonl"
        ev = log.append_event(
            ledger,
            discovery_id="RTZ-000184",
            event_type="discovery",
            content_sha256=rec_sha,
            timestamp_utc="2026-12-28T14:40:01Z",
            payload={"sbean_sha256": r_cand["canonical_sbean_sha256"]},
        )
        events = log.load_log_events(ledger)
        ok_chain, chain_errs = log.verify_hash_chain(events)
        self.assertTrue(ok_chain, chain_errs)
        self.assertEqual(ev["content_sha256"], rec_sha)
        self.assertEqual(store.get_json(rec_sha)["eligible_for_record"], True)

    def test_emit_pipeline_receipt_hybrid_signed_from_semantic_result(self) -> None:
        """Always exercises hybrid-ed25519-ml-dsa-65 signing + TransparencyLog append/verify."""
        res = pipeline.run_sbean_pipeline(self.a01_copy_path, replay_lean=True)
        ed_priv, ed_pub = signing.generate_ed25519_keypair(self.td, "ver-ed-1")
        keys = [{
            "key_id": "ver-ed-1",
            "algorithm": signing.ALG_ED25519,
            "roles": ["verifier"],
            "public_key_pem": ed_pub.read_text(encoding="utf-8"),
            "status": "active",
            "revoked_at_utc": None,
        }]
        signer_cfg: dict = {
            "algorithm": signing.ALG_ED25519,
            "private_key_path": ed_priv,
            "key_id": "ver-ed-1",
        }
        if signing.supports_ml_dsa_65():
            pq_priv, pq_pub = signing.generate_ml_dsa_65_keypair(self.td, "ver-pq-1")
            keys.append({
                "key_id": "ver-pq-1",
                "algorithm": signing.ALG_ML_DSA_65,
                "roles": ["verifier"],
                "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                "status": "active",
                "revoked_at_utc": None,
            })
            signer_cfg.update({
                "algorithm": signing.ALG_HYBRID,
                "pq_private_key_path": pq_priv,
                "pq_key_id": "ver-pq-1",
            })

        receipt = pipeline.emit_pipeline_receipt(
            res,
            timestamp_utc="2026-12-28T14:40:00Z",
            signing_key_ref="ver-ed-1",
            signer=signer_cfg,
        )
        keyring = {
            "schema_version": signing.KEYRING_SCHEMA_VERSION,
            "status": "test_ephemeral",
            "keys": keys,
        }
        ok_sig, err = signing.verify_receipt_signature(receipt, keyring, "verifier")
        self.assertTrue(ok_sig, err)
        if signing.supports_ml_dsa_65():
            self.assertEqual(receipt["signature"]["algorithm"], signing.ALG_HYBRID)

        store = cas.ContentStore(self.td)
        rec_sha = store.put_json(receipt)
        ledger = self.td / "ledger.jsonl"
        log.append_event(
            ledger,
            discovery_id="RTZ-000001",
            event_type="discovery",
            content_sha256=rec_sha,
            timestamp_utc="2026-12-28T14:40:01Z",
            payload={"race_id": res["race_id"]},
        )
        ok_chain, errs = log.verify_hash_chain(log.load_log_events(ledger))
        self.assertTrue(ok_chain, errs)
        self.assertEqual(hashlib.sha256(cas.canonical_json_bytes(receipt)).hexdigest(), rec_sha)

    def test_pipeline_propagates_production_isolation_policy(self) -> None:
        from unittest import mock

        pol = sandbox.production_isolation_policy()
        no_bwrap = {
            "bwrap": False, "bwrap_path": None, "unshare": False, "unshare_path": None,
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": False, "hard_fs_isolation": False, "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_bwrap):
            r_unavail = pipeline.run_sbean_pipeline(
                self.candidate_path, incumbent_cost=80, replay_lean=True, strict_bean=True, isolation_policy=pol
            )
        self.assertFalse(r_unavail["eligible_for_record"])
        self.assertEqual(r_unavail["isolation_receipt"]["sandbox_status"], "unavailable")
        self.assertEqual(r_unavail["dimensions"]["compiler_and_lowering_correctness"]["status"], "unavailable")

        caps = sandbox.probe_sandbox_capabilities()
        if not (caps["hard_fs_isolation"] and caps["hard_network_isolation"] and caps["hard_cgroup_limits"]):
            self.skipTest(sandbox.SKIPPED_LIVE_TEST_NOTE)
        r_live = pipeline.run_sbean_pipeline(
            self.candidate_path, incumbent_cost=80, replay_lean=True, isolation_policy=pol
        )
        self.assertTrue(r_live["eligible_for_record"], r_live)
        self.assertEqual(r_live["derived_cost"], 48)
        self.assertEqual(r_live["isolation_receipt"]["sandbox_status"], "enforced")
        self.assertTrue(r_live["isolation_receipt"]["enforced_isolation"]["systemd_run_cgroup_v2"])


if __name__ == "__main__":
    unittest.main()
