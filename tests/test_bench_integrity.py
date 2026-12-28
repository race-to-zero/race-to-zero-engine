# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""DEV FIXTURE integrity test suite covering calibration, attestation, funnel,
independent reconstruction, collusion resistance, and all 9 Wave X scenarios.

Pure CPU unittest suite using ephemeral OpenSSL 3.6.5 hybrid keys only.
"""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest

from bench import (
    ANOMALY_FLAGS,
    AttestationError,
    AttestationReport,
    BENCHMARK_INTEGRITY_DISCLAIMER,
    CALIBRATION_DISCLAIMER,
    CALIBRATION_WORKLOADS,
    CalibrationObservation,
    ConfidentialVMProvider,
    EVIDENCE_LEVEL_T0,
    EVIDENCE_LEVEL_T1,
    EVIDENCE_LEVEL_T2,
    EVIDENCE_LEVEL_T3,
    FEDERATED_PROTOCOL_VERSION,
    FIXTURE_BANNER,
    FUNNEL_STAGES,
    FederationError,
    FunnelCandidate,
    NullConsumerGPUProvider,
    NvidiaCCAttestationVerifier,
    OPERATOR_SCHEMA_VERSION,
    OperatorRegistry,
    SYNTHETIC_CALIBRATION_PROFILES,
    assign_confirmation_operators,
    check_stopping_rule,
    evaluate_calibration_session,
    evaluate_funnel_progression,
    generate_confirmation_calibration_cases,
    make_nominal_synthetic_observations,
    rank_and_allocate_replication,
    recalculate_paired_statistics,
    run_all_scenarios,
    verify_independent_reconstruction_receipt,
)
from bench.scenarios import main as scenarios_main
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
    sign_receipt,
)


class TestCalibrationSuite(unittest.TestCase):
    def test_nine_workloads_and_nominal_pass(self) -> None:
        self.assertEqual(len(CALIBRATION_WORKLOADS), 9)
        profile = SYNTHETIC_CALIBRATION_PROFILES["H100-SXM5-80GB"]
        self.assertTrue(profile.is_synthetic_reference)
        cases = generate_confirmation_calibration_cases("a" * 64, seed=42)
        digests = {k: str(v["input_digest_sha256"]) for k, v in cases.items()}
        obs = make_nominal_synthetic_observations(profile, expected_input_digests=digests)
        res = evaluate_calibration_session(obs, profile, expected_input_digests=digests)
        self.assertTrue(res.passed)
        self.assertEqual(res.review_disposition, "calibration_passed")
        self.assertEqual(res.disclaimer, CALIBRATION_DISCLAIMER)

    def test_all_nine_anomaly_flags_detected_and_routed_to_review(self) -> None:
        profile = SYNTHETIC_CALIBRATION_PROFILES["H100-SXM5-80GB"]
        nominal = make_nominal_synthetic_observations(profile)
        expected_digests = {o.workload_id: o.input_digest_sha256 for o in nominal}

        mutated: list[CalibrationObservation] = []
        for obs in nominal:
            if obs.workload_id == "memory_bound_proxy":
                # Drop one workload to trigger incomplete_benchmark_suite.
                continue
            if obs.workload_id == "dense_gemm":
                # Implausible perf + cross-workload inconsistency + degraded baseline + discrepancy.
                v = obs.observed_value * 2.5
                obs = CalibrationObservation(
                    workload_id=obs.workload_id,
                    observed_value=v,
                    observed_baseline_ms=obs.observed_baseline_ms * 1.5,
                    samples=(v * 0.5, v, v * 1.5),  # abnormal_variance
                    observed_clock_mhz=profile.expected_clock_mhz * 0.6,  # unexpected_clock_or_power_change
                    observed_power_watts=profile.expected_power_watts * 0.5,
                    peak_temp_c=95.0,  # thermal_throttling
                    input_digest_sha256="f" * 64,  # suspected_workload_substitution
                    reported_median_override=v * 0.8,  # measurement_discrepancy
                )
            mutated.append(obs)

        res = evaluate_calibration_session(mutated, profile, expected_input_digests=expected_digests)
        self.assertFalse(res.passed)
        self.assertEqual(res.review_disposition, "needs_independent_reproduction_and_review")
        self.assertEqual(set(res.anomaly_flags), set(ANOMALY_FLAGS))


class TestAttestationProviders(unittest.TestCase):
    def test_consumer_gpu_and_offline_verifiers_keep_elapsed_time_false(self) -> None:
        null_rep = NullConsumerGPUProvider().verify_evidence()
        self.assertEqual(null_rep.status, "unavailable")
        self.assertFalse(null_rep.hardware_authenticated)
        self.assertFalse(null_rep.elapsed_time_integrity)
        self.assertFalse(null_rep.bypasses_independent_replication)

        nv_rep = NvidiaCCAttestationVerifier().verify_evidence(
            {
                "evidence_format": "nvidia_cc_offline_claims_v1",
                "nonce": "0123456789abcdef",
                "gpu_arch": "sm_90",
                "driver_measurement_sha256": "1" * 64,
                "vbios_measurement_sha256": "2" * 64,
                "cc_mode_enabled": True,
                "offline_signature_verified": True,
                "software_measurement_verified": True,
            }
        )
        self.assertEqual(nv_rep.status, "verified_partial")
        self.assertTrue(nv_rep.hardware_authenticated)
        self.assertTrue(nv_rep.firmware_authenticated)
        self.assertTrue(nv_rep.software_authenticated)
        self.assertTrue(nv_rep.execution_integrity)
        self.assertFalse(nv_rep.elapsed_time_integrity)
        self.assertFalse(nv_rep.bypasses_independent_replication)

        cvm_rep = ConfidentialVMProvider().verify_evidence(
            {
                "tee_type": "intel_tdx",
                "measurement_sha256": "3" * 64,
                "host_software_digest_sha256": "4" * 64,
                "report_data_nonce": "fedcba9876543210",
                "firmware_svn": 2,
                "signature_verified_offline": True,
            }
        )
        self.assertTrue(cvm_rep.hardware_authenticated)
        self.assertFalse(cvm_rep.elapsed_time_integrity)
        self.assertFalse(cvm_rep.bypasses_independent_replication)

        # Hard invariant blocks elapsed_time_integrity=True or bypassing replication.
        with self.assertRaises(AttestationError):
            AttestationReport(
                provider_kind="nvidia_cc_offline",
                status="verified_partial",
                hardware_authenticated=True,
                firmware_authenticated=True,
                software_authenticated=True,
                execution_integrity=True,
                elapsed_time_integrity=True,
            )
        with self.assertRaises(AttestationError):
            AttestationReport(
                provider_kind="none_consumer_gpu",
                status="unavailable",
                hardware_authenticated=False,
                firmware_authenticated=False,
                software_authenticated=False,
                execution_integrity=False,
                elapsed_time_integrity=False,
                bypasses_independent_replication=True,
            )


class TestFunnelAndAssignment(unittest.TestCase):
    def test_six_stage_funnel_exploration_budget_and_stopping_rules(self) -> None:
        self.assertEqual(len(FUNNEL_STAGES), 6)
        base_ok = {s: True for s in FUNNEL_STAGES[:4]}
        c_unfrozen = FunnelCandidate(
            candidate_id="c-unfrozen",
            discovery_sha256="a" * 64,
            spec_sha256="b" * 64,
            current_stage="initial_gpu_screening",
            stage_results=base_ok,
            predicted_work_reduction=0.1,
            observed_screening_speedup=1.3,
            unexpectedness_score=0.2,
            existing_independent_replications=0,
            is_frozen=False,
        )
        self.assertFalse(evaluate_funnel_progression(c_unfrozen)["confirmation_inputs_released"])

        c_conventional = FunnelCandidate(
            candidate_id="c-conv",
            discovery_sha256="c" * 64,
            spec_sha256="b" * 64,
            current_stage="independent_confirmation",
            stage_results=base_ok,
            predicted_work_reduction=0.05,
            observed_screening_speedup=1.25,
            unexpectedness_score=0.1,
            existing_independent_replications=1,
            is_frozen=True,
            paired_samples_n=30,
            ci_low=1.12,
            ci_high=1.35,
        )
        c_unusual = FunnelCandidate(
            candidate_id="c-unusual",
            discovery_sha256="d" * 64,
            spec_sha256="b" * 64,
            current_stage="independent_confirmation",
            stage_results=base_ok,
            predicted_work_reduction=0.0,
            observed_screening_speedup=1.08,
            unexpectedness_score=0.95,
            existing_independent_replications=0,
            is_frozen=True,
        )
        alloc = rank_and_allocate_replication(
            [c_unfrozen, c_conventional, c_unusual],
            total_slots=2,
            exploration_budget_fraction=0.25,
        )
        self.assertEqual(alloc["allocated_exploration"], ["c-unusual"])
        self.assertEqual(alloc["allocated_exploitation"], ["c-conv"])
        self.assertEqual(alloc["withheld_unfrozen_confirmation_inputs"], ["c-unfrozen"])
        self.assertEqual(check_stopping_rule(paired_samples_n=30, ci_low=1.05, ci_high=1.20), "stop_clear_gain")
        self.assertEqual(check_stopping_rule(paired_samples_n=30, ci_low=0.80, ci_high=0.95), "stop_clear_regression")
        self.assertEqual(check_stopping_rule(paired_samples_n=120, ci_low=0.95, ci_high=1.05), "stop_budget_cap")

    def test_deterministic_confirmation_assignment_and_reconstruction_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            reg = OperatorRegistry()
            ops = []
            for login, uid, org in (
                ("contrib", 1, "org-contrib"),
                ("contrib-pal", 2, "org-contrib"),
                ("op-a", 10, "org-a"),
                ("op-b1", 20, "org-b"),
                ("op-b2", 21, "org-b"),
                ("op-c", 30, "org-c"),
            ):
                ed_priv, ed_pub = generate_ed25519_keypair(tmp, f"{login}-ed")
                pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, f"{login}-pq")
                op = reg.register(
                    {
                        "schema_version": OPERATOR_SCHEMA_VERSION,
                        "operator_id": {"github_login": login, "github_user_id": uid},
                        "organisation_id": org,
                        "public_keys": [
                            {
                                "key_id": f"{login}:ed",
                                "scheme": ALG_ED25519,
                                "public_key_pem_or_b64": ed_pub.read_text(encoding="utf-8"),
                                "status": "active",
                            },
                            {
                                "key_id": f"{login}:pq",
                                "scheme": ALG_ML_DSA_65,
                                "public_key_pem_or_b64": pq_pub.read_text(encoding="utf-8"),
                                "status": "active",
                            },
                        ],
                        "hardware_capabilities": [
                            {"device_class": "H100-SXM5-80GB", "arch": "sm_90", "memory_gb": 80, "supported_precisions": ["bf16"]}
                        ],
                        "local_acceptance_policy": {
                            "allowed_races": ["A01"],
                            "max_job_seconds": 900,
                            "max_jobs_per_day": 4,
                            "max_spend_usd": 0,
                        },
                        "availability": "online_opt_in",
                        "protocol_version": FEDERATED_PROTOCOL_VERSION,
                        "isolation_attestation_summary": {
                            "dedicated_host": True,
                            "network_disabled": True,
                            "secrets_absent": True,
                            "personal_mounts_absent": True,
                            "self_hosted_github_runner": False,
                            "local_emergency_stop_configured": True,
                        },
                    }
                )
                ops.append((op, ed_priv, pq_priv))

            a1 = assign_confirmation_operators(
                "1" * 64, "2" * 64, "org-contrib", [o[0] for o in ops], contributor_user_id=1, count=3
            )
            a2 = assign_confirmation_operators(
                "1" * 64, "2" * 64, "org-contrib", [o[0] for o in ops], contributor_user_id=1, count=3
            )
            self.assertEqual(a1, a2)
            self.assertEqual(len(a1), 3)
            self.assertNotIn("contrib:1", a1)
            self.assertNotIn("contrib-pal:2", a1)
            # At most one from org-b.
            org_b_count = sum(1 for x in a1 if x.startswith("op-b"))
            self.assertEqual(org_b_count, 1)

            # 10-step independent reconstruction receipt verification.
            op_a, ed_priv, pq_priv = ops[2]
            raw_recon = {
                "sbean_sha256": "5" * 64,
                "spec_version": 1,
                "verification_replay_ref": "lean-replay-0001",
                "pinned_bean_build": "bean-0.5.3@5460ec9",
                "compilation_passed": True,
                "resource_checks_passed": True,
                "compilation_mode": "independent_recompilation_from_sbean",
                "artifact_sha256": "6" * 64,
                "confirmation_input_sha256": "7" * 64,
                "inputs_were_fresh": True,
                "numerical_check_passed": True,
                "gradients_passed": True,
                "reference_benchmark_id": "a01-torch-sdpa-bwd-v1",
                "operator_key_id": "op-a:ed",
                "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
            }
            signed_recon = sign_receipt(
                raw_recon,
                ed_priv,
                "op-a:ed",
                algorithm=ALG_HYBRID,
                pq_private_key_path=pq_priv,
                pq_key_id="op-a:pq",
            )
            res = verify_independent_reconstruction_receipt(
                signed_recon,
                expected_sbean_sha256="5" * 64,
                expected_spec_version=1,
                expected_verification_ref="lean-replay-0001",
                pinned_bean_build="bean-0.5.3@5460ec9",
                expected_artifact_sha256="6" * 64,
                expected_confirmation_input_sha256="7" * 64,
                reference_benchmark_id="a01-torch-sdpa-bwd-v1",
                trusted_keyring=reg.export_public_keyring(),
            )
            self.assertTrue(res["verified"])
            self.assertEqual(res["compilation_mode"], "independent_recompilation_from_sbean")

            stats = recalculate_paired_statistics([10.0] * 30, [8.0] * 30)
            self.assertAlmostEqual(stats["median_speedup"], 1.25)
            self.assertGreater(stats["ci_low"], 1.0)


class TestNineScenariosEndToEnd(unittest.TestCase):
    def test_all_nine_wave_x_scenarios_and_cli(self) -> None:
        report = run_all_scenarios()
        self.assertIn("DEV FIXTURE — NOT REAL", report["banner"])
        self.assertEqual(report["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)
        sc = report["scenarios"]

        # 1. Genuine agreement -> T3
        self.assertEqual(sc["1_genuine_agreement"]["evidence_level"], EVIDENCE_LEVEL_T3)
        self.assertEqual(sc["1_genuine_agreement"]["outcome"], "reproducibly_faster")
        self.assertTrue(sc["1_genuine_agreement"]["statistical_confidence"])
        self.assertFalse(sc["1_genuine_agreement"]["work_record_awarded"])

        # 2. Fabricated contributor measurement -> T0 unaffected
        self.assertEqual(sc["2_fabricated_contributor_measurement"]["evidence_level"], EVIDENCE_LEVEL_T0)
        self.assertEqual(sc["2_fabricated_contributor_measurement"]["preliminary_claims"], 1)

        # 3. Conflicting independent measurements -> disputed
        self.assertEqual(sc["3_conflicting_independent_measurements"]["outcome"], "disputed")
        self.assertTrue(sc["3_conflicting_independent_measurements"]["conflicting_evidence"])

        # 4. Invalid numerical result -> rejected
        self.assertFalse(sc["4_invalid_numerical_result"]["numerical_verification"])
        self.assertEqual(sc["4_invalid_numerical_result"]["evidence_level"], EVIDENCE_LEVEL_T0)

        # 5. Degraded baseline -> flagged for review
        self.assertFalse(sc["5_degraded_baseline"]["calibration_passed"])
        self.assertEqual(sc["5_degraded_baseline"]["review_disposition"], "needs_independent_reproduction_and_review")
        self.assertIn("unexpected_baseline_degradation", sc["5_degraded_baseline"]["anomaly_flags"])

        # 6. Duplicate operator identities -> deduplicated to T1
        self.assertEqual(sc["6_duplicate_operator_identities"]["evidence_level"], EVIDENCE_LEVEL_T1)
        self.assertEqual(sc["6_duplicate_operator_identities"]["qualifying_operators"], 1)
        self.assertEqual(sc["6_duplicate_operator_identities"]["deduplicated_duplicates"], 1)

        # 7. Expired benchmark manifest -> rejected fail-closed
        self.assertTrue(sc["7_expired_benchmark_manifest"]["rejected"])

        # 8. Revoked measurement -> drops T2 -> T1, history preserved
        self.assertEqual(sc["8_revoked_measurement"]["before_level"], EVIDENCE_LEVEL_T2)
        self.assertEqual(sc["8_revoked_measurement"]["after_level"], EVIDENCE_LEVEL_T1)
        self.assertTrue(sc["8_revoked_measurement"]["revoked_evidence"])
        self.assertEqual(sc["8_revoked_measurement"]["revoked_history_count"], 1)

        # 9. Hardware-specific regression -> H100 faster T2, RTX 3090 slower T2, separate boards
        self.assertEqual(sc["9_hardware_specific_regression"]["h100_level"], EVIDENCE_LEVEL_T2)
        self.assertEqual(sc["9_hardware_specific_regression"]["h100_outcome"], "reproducibly_faster")
        self.assertEqual(sc["9_hardware_specific_regression"]["rtx3090_level"], EVIDENCE_LEVEL_T2)
        self.assertEqual(sc["9_hardware_specific_regression"]["rtx3090_outcome"], "reproducibly_slower")
        self.assertEqual(sc["9_hardware_specific_regression"]["separate_boards"], 2)
        self.assertFalse(sc["9_hardware_specific_regression"]["work_record_awarded"])

        # Verify CLI --json output cleanly.
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(scenarios_main(["--json"]), 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["banner"], FIXTURE_BANNER)
        self.assertEqual(len(parsed["scenarios"]), 9)


if __name__ == "__main__":
    unittest.main()
