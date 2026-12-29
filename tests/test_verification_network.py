# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for decentralized verification network, independence invariants, and scale projections."""

from __future__ import annotations

import copy
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline import network  # noqa: E402
from security import sandbox  # noqa: E402
from transparency import signing as t_signing  # noqa: E402
from transparency.cas import sha256_bytes  # noqa: E402
from worker.policy import WorkerPolicy  # noqa: E402


class TestNetworkRolesAndBoundaries(unittest.TestCase):
    """Verify 5 narrowly scoped roles, data-only publication, and asymmetric-only signing."""

    def test_five_roles_enforced(self) -> None:
        self.assertEqual(
            set(network.NETWORK_ROLES.keys()),
            {
                "intake_coordinator",
                "independent_verification_worker",
                "evidence_aggregator",
                "data_publication_bot",
                "approved_gpu_operator",
            },
        )
        for role in network.NETWORK_ROLES.values():
            self.assertFalse(role.allows_arbitrary_code)
            self.assertFalse(role.public_self_hosted_runner)
            self.assertFalse(role.privileged_issue_workflow)
            self.assertFalse(role.uses_shared_secret)
            self.assertFalse(role.admin_bypass)

        for bad_kw in (
            {"allows_arbitrary_code": True},
            {"public_self_hosted_runner": True},
            {"privileged_issue_workflow": True},
            {"uses_shared_secret": True},
            {"admin_bypass": True},
        ):
            with self.assertRaises(network.NetworkSecurityError):
                network.NetworkRole(name="bad", permissions=("x",), **bad_kw)

    def test_forbidden_symmetric_and_hmac_schemes_rejected(self) -> None:
        for bad in ("hmac", "HMAC-SHA256", "hs256", "symmetric", "shared_secret", "none"):
            with self.assertRaises(network.NetworkSecurityError):
                network.validate_asymmetric_scheme(bad)
        self.assertEqual(network.validate_asymmetric_scheme("ed25519"), "Ed25519")
        self.assertEqual(network.validate_asymmetric_scheme("ML-DSA-65"), "ML-DSA-65")

    def test_data_only_publication_boundary(self) -> None:
        ok = network.validate_data_only_publication({"data/competition/m03.json": b'{"ok":true}'})
        self.assertTrue(ok["ok"], ok)
        bad = network.validate_data_only_publication({"checkers/evil.py": b"print(1)"})
        self.assertFalse(bad["ok"])
        bad_wf = network.validate_data_only_publication({".github/workflows/pwn.yml": b"name: x"})
        self.assertFalse(bad_wf["ok"])

    def test_pull_task_index_integrity_and_policy_bound(self) -> None:
        snapshot = {
            "generated_at": "2026-12-28T16:00:00Z",
            "fixture_mode": "development_only",
            "families": [
                {"id": "M03", "title": "Ternary GEMV", "domain": "Machine learning", "phase": "backlog", "publication": "open"},
                {"id": "N03", "title": "Sparse SpMV", "domain": "General computing", "phase": "backlog", "publication": "open"},
            ],
            "open_races": [
                {"race_id": "M03", "spec_version": 1, "status": "open"},
                {"race_id": "N03", "spec_version": 1, "status": "open"},
            ],
            "entries": [],
            "gpu_timings": [],
            "handoffs": [],
        }
        idx = network.build_pull_task_index(snapshot, index_id="idx-test")
        self.assertTrue(idx.verify_integrity())
        policy = WorkerPolicy(max_active_tasks=1, allowed_modes=("verify",), excluded_races=())
        pulled = network.pull_tasks_for_worker(idx, policy, seed=42)
        self.assertLessEqual(len(pulled), 1)

        # Tampered index rejected.
        tampered = copy.deepcopy(idx)
        object.__setattr__(tampered, "index_sha256", "0" * 64)
        with self.assertRaises(network.NetworkSecurityError):
            network.pull_tasks_for_worker(tampered, policy, seed=42)


class TestVerificationNetworkAggregation(unittest.TestCase):
    """Operator independence, revocation, formal-proof gate, disagreement isolation, GPU separation."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_net_")
        self.td = pathlib.Path(self.tmp.name)
        self.reg = network.OperatorRegistry()
        self.keys: dict[str, tuple[pathlib.Path, pathlib.Path]] = {}
        for oid, org, role in (
            ("op-a1", "org-alpha", "independent_verification_worker"),
            ("op-a2", "org-alpha", "independent_verification_worker"),
            ("op-b1", "org-beta", "independent_verification_worker"),
            ("op-c1", "org-gamma", "independent_verification_worker"),
            ("gpu-1", "org-gpu-1", "approved_gpu_operator"),
            ("gpu-2", "org-gpu-2", "approved_gpu_operator"),
        ):
            priv, pub = t_signing.generate_ed25519_keypair(self.td, f"k-{oid}")
            self.keys[oid] = (priv, pub)
            self.reg.register(
                network.VerificationOperator(oid, org, f"k-{oid}", "Ed25519", role, pub.read_text("utf-8"))
            )
        self.net = network.DecentralisedVerifierNetwork(self.reg, min_distinct_orgs=2)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _make_job(self, job_id: str, race_id: str, payload: bytes) -> network.VerificationJob:
        return network.VerificationJob(
            job_id=job_id,
            submission_id=network.compute_submission_id(payload, race_id, 1),
            submission_sha256=sha256_bytes(payload),
            race_id=race_id,
            spec_version=1,
            toolchain_version="lean4:4.14.0",
            cost_metric="binary_add_sub_ops" if race_id == "M03" else "lru_block_reads",
            created_at_utc="2026-12-28T16:00:00Z",
        )

    def _sign(
        self,
        job: network.VerificationJob,
        oid: str,
        org: str,
        res_dig: str,
        *,
        cost: int | None = 48,
        proof_present: bool = True,
        proof_status: str = "proved",
        tier: str = "official_acceptance_eligible",
    ) -> dict:
        return network.sign_network_receipt(
            job=job,
            verifier_id=oid,
            operator_org=org,
            key_id=f"k-{oid}",
            private_key_path=self.keys[oid][0],
            result_digest=res_dig,
            derived_cost=cost,
            formal_proof_present=proof_present,
            formal_proof_status=proof_status,
            acceptance_tier=tier,
        )

    def test_quorum_duplicates_self_org_revocation_and_permissionless(self) -> None:
        job = self._make_job("JOB-M03-1", "M03", b'{"plan":48}')
        dig = sha256_bytes(b"proved:48")

        r_a1 = self._sign(job, "op-a1", "org-alpha", dig)
        r_a2 = self._sign(job, "op-a2", "org-alpha", dig)  # same org as op-a1!
        r_b1 = self._sign(job, "op-b1", "org-beta", dig)
        r_perm = self._sign(job, "op-c1", "org-gamma", dig, tier="permissionless_replay")

        # Only org-alpha (2 operators -> 1 org) + permissionless_replay -> still provisional!
        res_prov = self.net.aggregate_job(job, [r_a1, r_a2, r_perm])
        self.assertEqual(res_prov["status"], "provisional_awaiting_quorum")
        self.assertFalse(res_prov["official_acceptance_eligible"])
        self.assertEqual(res_prov["distinct_verifier_orgs"], ["org-alpha"])
        self.assertEqual(res_prov["permissionless_replay_count"], 1)

        # Adding contributor_org="org-alpha" blocks self-org verification!
        res_self = self.net.aggregate_job(job, [r_a1, r_b1], contributor_org="org-alpha")
        self.assertEqual(res_self["status"], "provisional_awaiting_quorum")
        self.assertEqual(res_self["distinct_verifier_orgs"], ["org-beta"])

        # Two distinct non-contributor orgs with formal proof -> eligible!
        res_ok = self.net.aggregate_job(job, [r_a1, r_a2, r_a1, r_b1, r_perm], contributor_org="org-contrib")
        self.assertEqual(res_ok["status"], "official_acceptance_eligible")
        self.assertTrue(res_ok["official_acceptance_eligible"])
        self.assertEqual(res_ok["distinct_verifier_orgs"], ["org-alpha", "org-beta"])
        self.assertGreaterEqual(len(res_ok["rejected_receipts"]), 2)

        # Revoke op-b1 -> falls back to provisional!
        self.reg.revoke("op-b1", "Compromised host")
        res_rev = self.net.aggregate_job(job, [r_a1, r_b1])
        self.assertEqual(res_rev["status"], "provisional_awaiting_quorum")
        self.assertFalse(res_rev["official_acceptance_eligible"])

    def test_multiple_signatures_never_substitute_for_formal_proof(self) -> None:
        job = self._make_job("JOB-M03-NOPROOF", "M03", b'{"plan":"heuristic"}')
        dig = sha256_bytes(b"unproved")
        r_a = self._sign(job, "op-a1", "org-alpha", dig, cost=40, proof_present=False, proof_status="unverified")
        r_b = self._sign(job, "op-b1", "org-beta", dig, cost=40, proof_present=False, proof_status="unverified")
        r_c = self._sign(job, "op-c1", "org-gamma", dig, cost=40, proof_present=False, proof_status="unverified")
        res = self.net.aggregate_job(job, [r_a, r_b, r_c])
        self.assertEqual(res["status"], "rejected_no_formal_proof")
        self.assertFalse(res["official_acceptance_eligible"])
        self.assertEqual(len(res["distinct_verifier_orgs"]), 3)

    def test_disagreement_isolates_only_affected_race(self) -> None:
        job_m03 = self._make_job("JOB-M03-SPLIT", "M03", b'{"plan":"split"}')
        job_n03 = self._make_job("JOB-N03-OK", "N03", b'{"order":[0,2,6,3,4,7,1,5]}')
        r_a = self._sign(job_m03, "op-a1", "org-alpha", sha256_bytes(b"48"), cost=48)
        r_b = self._sign(job_m03, "op-b1", "org-beta", sha256_bytes(b"52"), cost=52)
        res_split = self.net.aggregate_job(job_m03, [r_a, r_b])
        self.assertEqual(res_split["status"], "suspended_disagreement")
        self.assertIn("M03", self.net.suspended_races)

        # Unrelated race N03 is NOT stalled!
        n_dig = sha256_bytes(b"n03:12")
        n_a = self._sign(job_n03, "op-a1", "org-alpha", n_dig, cost=12)
        n_b = self._sign(job_n03, "op-b1", "org-beta", n_dig, cost=12)
        res_n03 = self.net.aggregate_job(job_n03, [n_a, n_b])
        self.assertEqual(res_n03["status"], "official_acceptance_eligible")
        self.assertTrue(res_n03["official_acceptance_eligible"])

    def test_gpu_benchmark_requires_approved_ops_and_never_earns_record(self) -> None:
        job = self._make_job("JOB-A01-GPU", "A01", b'{"tile":64}')
        g1 = network.sign_gpu_benchmark_receipt(
            job=job, operator_id="gpu-1", operator_org="org-gpu-1", key_id="k-gpu-1",
            private_key_path=self.keys["gpu-1"][0], hardware_class="H100", precision="bf16",
            median_ratio=1.20, ci95_low=1.14, ci95_high=1.26, includes_backward=True,
        )
        g2 = network.sign_gpu_benchmark_receipt(
            job=job, operator_id="gpu-2", operator_org="org-gpu-2", key_id="k-gpu-2",
            private_key_path=self.keys["gpu-2"][0], hardware_class="H100", precision="bf16",
            median_ratio=1.18, ci95_low=1.11, ci95_high=1.25, includes_backward=True,
        )
        # Single approved operator = provisional.
        r1 = self.net.aggregate_gpu_benchmark(job, [g1])
        self.assertEqual(r1["gpu_status"], "provisional")
        self.assertFalse(r1["reproduced_gain"])
        self.assertFalse(r1["earns_record"])

        # Two distinct approved GPU orgs with CI > 1x = reproduced_gain (still earns_record=False!).
        r2 = self.net.aggregate_gpu_benchmark(job, [g1, g2])
        self.assertEqual(r2["gpu_status"], "reproduced_gain")
        self.assertTrue(r2["reproduced_gain"])
        self.assertFalse(r2["earns_record"])

        # Non-GPU verifier role rejected.
        bad_role = network.sign_gpu_benchmark_receipt(
            job=job, operator_id="op-a1", operator_org="org-alpha", key_id="k-op-a1",
            private_key_path=self.keys["op-a1"][0], hardware_class="H100", precision="bf16",
            median_ratio=2.0, ci95_low=1.9, ci95_high=2.1, includes_backward=True,
        )
        r3 = self.net.aggregate_gpu_benchmark(job, [bad_role])
        self.assertEqual(r3["gpu_status"], "unmeasured")
        self.assertEqual(len(r3["rejected_receipts"]), 1)

    def test_scale_projections_and_synthetic_demo(self) -> None:
        p100 = network.project_github_scale(100)
        p1k = network.project_github_scale(1000)
        p10k = network.project_github_scale(10000)
        self.assertTrue(p100["analytical_projection_only"])
        self.assertLess(p100["github_api_calls_per_day"], p1k["github_api_calls_per_day"])
        self.assertLess(p1k["github_api_calls_per_day"], p10k["github_api_calls_per_day"])
        self.assertLess(p100["ci_minutes_per_month"], p1k["ci_minutes_per_month"])
        self.assertLess(p1k["ci_minutes_per_month"], p10k["ci_minutes_per_month"])

        demo = network.run_synthetic_network_demo(self.td / "demo")
        self.assertTrue(demo["synthetic_demo_only"])
        self.assertTrue(demo["aggregation"]["official_acceptance_eligible"])
        self.assertTrue(demo["gpu_aggregation"]["reproduced_gain"])
        self.assertFalse(demo["gpu_aggregation"]["earns_record"])

    def test_hybrid_operator_requires_ml_dsa_65_public_key(self) -> None:
        """L-10b: hybrid operator registration fails closed without ML-DSA-65 pubkey."""
        ed_pem = self.keys["op-a1"][1].read_text("utf-8")
        with self.assertRaises(network.NetworkSecurityError):
            network.VerificationOperator(
                "op-hyb-missing",
                "org-hyb",
                "k-hyb-ed",
                "hybrid-ed25519-ml-dsa-65",
                "independent_verification_worker",
                ed_pem,
            )

    def test_hybrid_receipt_fail_closed_when_ml_dsa_65_unavailable(self) -> None:
        """L-10b: OpenSSL < 3.5 must fail closed on hybrid receipts (never skip PQ check)."""
        job = self._make_job("JOB-HYB-NOCRYPTO", "M03", b'{"plan":48}')
        ed_pem = self.keys["op-a1"][1].read_text("utf-8")
        op = network.VerificationOperator(
            "op-hyb-fc",
            "org-hyb-fc",
            "k-hyb-ed",
            "hybrid-ed25519-ml-dsa-65",
            "independent_verification_worker",
            ed_pem,
            ml_dsa_65_public_key_pem="-----BEGIN PUBLIC KEY-----\nPLACEHOLDER\n-----END PUBLIC KEY-----\n",
            ml_dsa_65_key_id="k-hyb-pq",
        )
        reg = network.OperatorRegistry()
        reg.register(op)
        fake_receipt = {
            "job_id": job.job_id,
            "submission_sha256": job.submission_sha256,
            "race_id": job.race_id,
            "spec_version": job.spec_version,
            "toolchain_version": job.toolchain_version,
            "verifier_id": "op-hyb-fc",
            "operator_org": "org-hyb-fc",
            "result_digest": sha256_bytes(b"ok"),
        }
        payload_sha = sha256_bytes(network._receipt_signing_bytes(fake_receipt))
        fake_receipt["signature"] = {
            "algorithm": "hybrid-ed25519-ml-dsa-65",
            "payload_sha256": payload_sha,
            "signatures": [],
        }
        with mock.patch.object(t_signing, "supports_ml_dsa_65", return_value=False):
            ok, err = network.verify_network_receipt(fake_receipt, job, reg)
        self.assertFalse(ok)
        self.assertEqual(err, t_signing.ML_DSA_65_REQUIRED_MSG)

    @unittest.skipUnless(t_signing.supports_ml_dsa_65(), "OpenSSL >= 3.5 required for live ML-DSA-65")
    def test_live_hybrid_ed25519_ml_dsa_65_receipt_and_tamper(self) -> None:
        """L-10b: end-to-end dual-key hybrid Ed25519 + ML-DSA-65 signing, verification & tamper check."""
        ed_priv, ed_pub = t_signing.generate_ed25519_keypair(self.td, "k-hyb-ed-1")
        pq_priv, pq_pub = t_signing.generate_ml_dsa_65_keypair(self.td, "k-hyb-pq-1")
        self.reg.register(
            network.VerificationOperator(
                "op-hyb-1",
                "org-hyb-1",
                "k-hyb-ed-1",
                "hybrid-ed25519-ml-dsa-65",
                "independent_verification_worker",
                ed_pub.read_text("utf-8"),
                ml_dsa_65_public_key_pem=pq_pub.read_text("utf-8"),
                ml_dsa_65_key_id="k-hyb-pq-1",
            )
        )
        job = self._make_job("JOB-HYB-LIVE", "M03", b'{"plan":48}')
        dig = sha256_bytes(b"proved:hybrid:48")
        r_hyb = network.sign_network_receipt(
            job=job,
            verifier_id="op-hyb-1",
            operator_org="org-hyb-1",
            key_id="k-hyb-ed-1",
            private_key_path=ed_priv,
            algorithm="hybrid-ed25519-ml-dsa-65",
            result_digest=dig,
            derived_cost=48,
            formal_proof_present=True,
            formal_proof_status="proved",
            pq_private_key_path=pq_priv,
            pq_key_id="k-hyb-pq-1",
        )
        ok, err = network.verify_network_receipt(r_hyb, job, self.reg)
        self.assertTrue(ok, err)

        # Tamper with PQ signature leg -> MUST fail!
        tampered_pq = copy.deepcopy(r_hyb)
        pq_b64 = tampered_pq["signature"]["signatures"][1]["sig_b64"]
        tampered_pq["signature"]["signatures"][1]["sig_b64"] = ("A" if pq_b64[0] != "A" else "B") + pq_b64[1:]
        ok_bad, _ = network.verify_network_receipt(tampered_pq, job, self.reg)
        self.assertFalse(ok_bad)

        # Tamper with PQ key_id -> MUST fail!
        tampered_kid = copy.deepcopy(r_hyb)
        tampered_kid["signature"]["signatures"][1]["key_id"] = "k-wrong-pq"
        ok_kid, _ = network.verify_network_receipt(tampered_kid, job, self.reg)
        self.assertFalse(ok_kid)

        # Hybrid receipt + second distinct org reaches quorum; duplicate hybrid replay rejected!
        r_b = self._sign(job, "op-b1", "org-beta", dig)
        agg = self.net.aggregate_job(job, [r_hyb, r_hyb, r_b])
        self.assertEqual(agg["status"], "official_acceptance_eligible")
        self.assertEqual(agg["distinct_verifier_orgs"], ["org-beta", "org-hyb-1"])
        self.assertEqual(len(agg["rejected_receipts"]), 1)

    def test_execute_verification_in_sandbox_fail_closed_and_live(self) -> None:
        job = self._make_job("JOB-SB-1", "M03", b'{"plan":48}')
        no_caps = {
            "bwrap": False, "bwrap_path": None,
            "unshare": False, "unshare_path": None,
            "systemd_run_cgroup_v2": False, "systemd_run_path": None,
            "rlimit_cpu": True, "rlimit_fsize": True,
            "hard_network_isolation": False, "hard_fs_isolation": False, "hard_cgroup_limits": False,
        }
        with mock.patch.object(sandbox, "probe_sandbox_capabilities", return_value=no_caps):
            res_unavail = network.execute_verification_in_sandbox(
                job, ["/usr/bin/python3", "-c", "raise RuntimeError('nope')"], require_hard_isolation=True
            )
        self.assertEqual(res_unavail["status"], "unavailable")
        self.assertFalse(res_unavail["executed"])
        self.assertFalse(res_unavail["formal_proof_present"])

        caps = sandbox.probe_sandbox_capabilities()
        if caps["bwrap"]:
            res_live = network.execute_verification_in_sandbox(
                job, ["/usr/bin/python3", "-c", "print('ok-isolated')"], require_hard_isolation=True
            )
            self.assertEqual(res_live["status"], "completed")
            self.assertTrue(res_live["executed"])
            self.assertEqual(res_live["stdout"].strip(), "ok-isolated")
            self.assertFalse(res_live["formal_proof_present"])

    def test_strict_boolean_and_finite_float_evidence_enforcement(self) -> None:
        job = self._make_job("JOB-BOOL-1", "M03", b'{"plan":48}')
        dig = sha256_bytes(b"ok")
        priv, _ = self.keys["op-a1"]
        for bad_proof in ("false", "true", 1, 0, None, [], {}):
            with self.assertRaises(network.NetworkSecurityError, msg=repr(bad_proof)):
                network.sign_network_receipt(
                    job=job,
                    verifier_id="op-a1",
                    operator_org="org-alpha",
                    key_id="k-op-a1",
                    private_key_path=priv,
                    result_digest=dig,
                    derived_cost=48,
                    formal_proof_present=bad_proof,  # type: ignore[arg-type]
                    formal_proof_status="proved",
                )
        g_priv, _ = self.keys["gpu-1"]
        for bad_bwd in ("false", 1, None):
            with self.assertRaises(network.NetworkSecurityError):
                network.sign_gpu_benchmark_receipt(
                    job=job,
                    operator_id="gpu-1",
                    operator_org="org-gpu-1",
                    key_id="k-gpu-1",
                    private_key_path=g_priv,
                    hardware_class="H100",
                    precision="bf16",
                    median_ratio=1.2,
                    ci95_low=1.1,
                    ci95_high=1.3,
                    includes_backward=bad_bwd,  # type: ignore[arg-type]
                )
        for bad_f in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(network.NetworkSecurityError):
                network.sign_gpu_benchmark_receipt(
                    job=job,
                    operator_id="gpu-1",
                    operator_org="org-gpu-1",
                    key_id="k-gpu-1",
                    private_key_path=g_priv,
                    hardware_class="H100",
                    precision="bf16",
                    median_ratio=bad_f,
                    ci95_low=1.1,
                    ci95_high=1.3,
                    includes_backward=True,
                )


if __name__ == "__main__":
    unittest.main()
