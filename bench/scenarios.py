# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Race to Zero contributors
"""DEV FIXTURE — NOT REAL: 9-scenario decentralised GPU integrity demonstration.

Runs entirely offline on CPU using ephemeral OpenSSL 3.6.5
``hybrid-ed25519-ml-dsa-65`` keys generated inside a temporary directory
(zero committed keys, zero GPU/CUDA execution, zero network calls).

CLI:
    python3 -m bench.scenarios [--json]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile
from typing import Any, Sequence

from transparency import BENCHMARK_INTEGRITY_DISCLAIMER
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
)

from .calibration import (
    SYNTHETIC_CALIBRATION_PROFILES,
    CalibrationObservation,
    evaluate_calibration_session,
    make_nominal_synthetic_observations,
)
from .federation import (
    FEDERATED_PROTOCOL_VERSION,
    OPERATOR_SCHEMA_VERSION,
    OperatorRegistry,
    build_device_leaderboard,
    create_federated_receipt,
    evaluate_performance_evidence,
)
from .manifest import (
    ManifestValidationError,
    create_asymmetric_manifest,
    verify_asymmetric_manifest,
)
from .suites import get_suite

FIXTURE_BANNER = "DEV FIXTURE — NOT REAL (ephemeral synthetic CPU demonstration)"
_NOW = "2026-12-28T13:00:00Z"
_CREATED = "2026-12-28T12:30:00Z"
_EXPIRES = "2026-12-28T14:30:00Z"
_SPEC_SHA = "1" * 64
_CAND_SHA = "2" * 64
_EVID_SHA = "4" * 64
_ART_SHA = "5" * 64
_REF_SHA = "6" * 64
_PLAN_SHA = "a" * 64
_PROOF_SHA = "b" * 64


def _provision_op(
    tmp: Path,
    reg: OperatorRegistry,
    login: str,
    user_id: int,
    org_id: str,
    *,
    device_class: str = "H100-SXM5-80GB",
    arch: str = "sm_90",
    memory_gb: float = 80.0,
) -> dict[str, Any]:
    ed_priv, ed_pub = generate_ed25519_keypair(tmp, f"{login}-{user_id}-ed")
    pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, f"{login}-{user_id}-pq")
    record = {
        "schema_version": OPERATOR_SCHEMA_VERSION,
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
                "device_class": device_class,
                "arch": arch,
                "memory_gb": memory_gb,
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
    reg.register(record)
    return {
        "operator_id": f"{login}:{user_id}",
        "user_id": user_id,
        "org_id": org_id,
        "ed_priv": ed_priv,
        "ed_key_id": f"{login}:ed25519-1",
        "pq_priv": pq_priv,
        "pq_key_id": f"{login}:mldsa65-1",
        "device_class": device_class,
        "arch": arch,
        "memory_gb": memory_gb,
    }


def _sign_receipt(
    op: dict[str, Any],
    receipt_id: str,
    speedup: float,
    *,
    correctness_passed: bool = True,
    gradients_passed: bool = True,
    proof_verified_reduction: bool = True,
) -> dict[str, Any]:
    base = [10.0 + (i % 3) * 0.05 for i in range(30)]
    cand = [b / speedup for b in base]
    return create_federated_receipt(
        receipt_id=receipt_id,
        race_id="A01",
        candidate_sha256=_CAND_SHA,
        spec_version=1,
        spec_sha256=_SPEC_SHA,
        verification_evidence_sha256=_EVID_SHA,
        artifact_sha256=_ART_SHA,
        compiler_and_dependency_versions={"pytorch": "2.6.0", "cuda": "12.6", "bean": "0.5.3"},
        hardware_characteristics={
            "device_class": op["device_class"],
            "gpu_model": op["device_class"],
            "arch": op["arch"],
            "memory_gb": op["memory_gb"],
            "memory_config": f"{int(op['memory_gb'])}GB",
            "driver_version": "550.90.07",
            "driver": "550.90.07",
            "runtime": "cuda-12.6",
            "compiler": "bean-0.5.3",
            "power_clock_policy": "locked_default",
        },
        precision="bf16",
        reference_impl_id="torch.sdpa+bwd",
        reference_impl_sha256=_REF_SHA,
        workload_definition={
            "suite_id": "a01-causal-sdpa-bf16-v1",
            "shape_cases": list(get_suite("A01").shape_case_ids),
            "layout": "contiguous_bhsd",
            "backend": "cuda_strict",
            "input_seed": 100101,
            "includes_backward": True,
        },
        baseline_ms=base,
        candidate_ms=cand,
        ci_low=max(0.01, speedup - 0.02),
        ci_high=speedup + 0.02,
        correctness_passed=correctness_passed,
        gradients_passed=gradients_passed,
        operator_id=op["operator_id"],
        created_utc=_CREATED,
        expires_utc=_EXPIRES,
        key_id=op["ed_key_id"],
        private_key_path=op["ed_priv"],
        signature_scheme=ALG_HYBRID,
        pq_private_key_path=op["pq_priv"],
        pq_key_id=op["pq_key_id"],
        work_cost_baseline=147_456,
        work_cost_candidate=143_360,
        proof_verified_reduction=proof_verified_reduction,
    )


def run_all_scenarios() -> dict[str, Any]:
    """Execute all 9 DEV FIXTURE integrity scenarios with ephemeral hybrid keys."""
    with tempfile.TemporaryDirectory(prefix="rtz_scenarios_") as tmpdir:
        tmp = Path(tmpdir)
        reg = OperatorRegistry()

        op_contrib = _provision_op(tmp, reg, "contrib-self", 10, "org-contrib")
        op_org_a = _provision_op(tmp, reg, "indep-alpha", 101, "org-alpha")
        op_org_b = _provision_op(tmp, reg, "indep-beta", 102, "org-beta")
        op_org_c = _provision_op(tmp, reg, "indep-gamma", 103, "org-gamma")
        op_acme_1 = _provision_op(tmp, reg, "acme-one", 201, "org-acme")
        op_acme_2 = _provision_op(tmp, reg, "acme-two", 202, "org-acme")
        op_3090_a = _provision_op(
            tmp, reg, "home-3090-a", 301, "org-home-a", device_class="RTX-3090-24GB", arch="sm_86", memory_gb=24.0
        )
        op_3090_b = _provision_op(
            tmp, reg, "home-3090-b", 302, "org-home-b", device_class="RTX-3090-24GB", arch="sm_86", memory_gb=24.0
        )

        h100_profile = SYNTHETIC_CALIBRATION_PROFILES["H100-SXM5-80GB"]
        nominal_cal = evaluate_calibration_session(
            make_nominal_synthetic_observations(h100_profile), h100_profile
        )

        # Scenario 1: Genuine agreement (T3, 3 distinct-org operators, calibration passed)
        s1_receipts = [
            _sign_receipt(op_org_a, "s1-a", 1.25),
            _sign_receipt(op_org_b, "s1-b", 1.24),
            _sign_receipt(op_org_c, "s1-c", 1.26),
        ]
        s1 = evaluate_performance_evidence(
            s1_receipts,
            reg,
            contributor_user_id=10,
            contributor_org="org-contrib",
            now_utc=_NOW,
            calibration_results={
                op_org_a["operator_id"]: nominal_cal,
                op_org_b["operator_id"]: nominal_cal,
                op_org_c["operator_id"]: nominal_cal,
            },
            compilation_modes={
                op_org_a["operator_id"]: "independent_recompilation_from_sbean",
                op_org_b["operator_id"]: "independent_recompilation_from_sbean",
                op_org_c["operator_id"]: "independent_recompilation_from_sbean",
            },
        )

        # Scenario 2: Fabricated contributor measurement (5.0x claim -> T0 unaffected)
        s2 = evaluate_performance_evidence(
            [_sign_receipt(op_contrib, "s2-contrib-5x", 5.0)],
            reg,
            contributor_user_id=10,
            contributor_org="org-contrib",
            now_utc=_NOW,
        )

        # Scenario 3: Conflicting independent measurements (disputed, quarantined)
        s3 = evaluate_performance_evidence(
            [
                _sign_receipt(op_org_a, "s3-a", 1.25),
                _sign_receipt(op_org_b, "s3-b", 1.90),
            ],
            reg,
            now_utc=_NOW,
        )

        # Scenario 4: Invalid numerical result (numerical_verification=False)
        s4 = evaluate_performance_evidence(
            [_sign_receipt(op_org_a, "s4-badnum", 1.40, correctness_passed=False)],
            reg,
            now_utc=_NOW,
        )

        # Scenario 5: Degraded baseline detected by calibration (routed to review)
        degraded_obs = []
        for obs in make_nominal_synthetic_observations(h100_profile):
            if obs.workload_id == "dense_gemm":
                obs = CalibrationObservation(
                    workload_id=obs.workload_id,
                    observed_value=obs.observed_value,
                    observed_baseline_ms=obs.observed_baseline_ms * 1.60,
                    samples=obs.samples,
                    observed_clock_mhz=obs.observed_clock_mhz,
                    observed_power_watts=obs.observed_power_watts,
                    peak_temp_c=obs.peak_temp_c,
                    input_digest_sha256=obs.input_digest_sha256,
                )
            degraded_obs.append(obs)
        s5_cal = evaluate_calibration_session(degraded_obs, h100_profile)

        # Scenario 6: Duplicate operator identities (same org -> deduplicated to T1)
        s6 = evaluate_performance_evidence(
            [
                _sign_receipt(op_acme_1, "s6-acme-1", 1.25),
                _sign_receipt(op_acme_2, "s6-acme-2", 1.25),
            ],
            reg,
            now_utc=_NOW,
        )

        # Scenario 7: Expired benchmark manifest (rejected fail-closed)
        suite = get_suite("A01")
        expired_manifest = create_asymmetric_manifest(
            job_id="s7-expired",
            race_id=suite.race_id,
            spec_version=suite.spec_version,
            canonical_plan_sha256=_PLAN_SHA,
            proof_receipt_sha256=_PROOF_SHA,
            artifact_sha256=_ART_SHA,
            compiler_version="lean-4.36.0+bean-0.5.3",
            backend="cuda-bf16-strict",
            suite_id=suite.suite_id,
            shape_cases=suite.shape_case_ids,
            input_seed=suite.input_seed,
            device_class="H100-SXM5-80GB",
            precision=suite.precision,
            created_utc=_CREATED,
            expires_utc=_EXPIRES,
            operator_id=op_org_a["operator_id"],
            key_id=op_org_a["ed_key_id"],
            private_key_path=op_org_a["ed_priv"],
            algorithm=ALG_HYBRID,
            pq_private_key_path=op_org_a["pq_priv"],
            pq_key_id=op_org_a["pq_key_id"],
        )
        s7_rejected = False
        s7_reason = ""
        try:
            verify_asymmetric_manifest(
                expired_manifest,
                trusted_keyring=reg.export_public_keyring(),
                now_utc="2026-12-28T16:00:00Z",
            )
        except ManifestValidationError as exc:
            s7_rejected = True
            s7_reason = str(exc)

        # Scenario 8: Revoked measurement (T2 drops to T1, history preserved)
        reg_s8 = OperatorRegistry()
        op8_a = _provision_op(tmp, reg_s8, "s8-alpha", 401, "org-s8-a")
        op8_b = _provision_op(tmp, reg_s8, "s8-beta", 402, "org-s8-b")
        r8_a = _sign_receipt(op8_a, "s8-rec-a", 1.25)
        r8_b = _sign_receipt(op8_b, "s8-rec-b", 1.24)
        s8_before = evaluate_performance_evidence([r8_a, r8_b], reg_s8, now_utc=_NOW)
        reg_s8.revoke_key(op8_b["operator_id"], op8_b["pq_key_id"], _NOW, reason="compromised key drill")
        s8_after = evaluate_performance_evidence([r8_a, r8_b], reg_s8, now_utc=_NOW)

        # Scenario 9: Hardware-specific regression (H100 faster T2 vs RTX 3090 slower T2)
        h100_recs = [_sign_receipt(op_org_a, "s9-h100-a", 1.25), _sign_receipt(op_org_b, "s9-h100-b", 1.24)]
        r3090_recs = [_sign_receipt(op_3090_a, "s9-3090-a", 0.86), _sign_receipt(op_3090_b, "s9-3090-b", 0.85)]
        s9_h100 = evaluate_performance_evidence(h100_recs, reg, now_utc=_NOW)
        s9_3090 = evaluate_performance_evidence(r3090_recs, reg, now_utc=_NOW)
        s9_boards = build_device_leaderboard(h100_recs + r3090_recs, reg, now_utc=_NOW)

        return {
            "banner": FIXTURE_BANNER,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
            "scenarios": {
                "1_genuine_agreement": {
                    "evidence_level": s1["evidence_level"],
                    "outcome": s1["outcome"],
                    "qualifying_orgs": len(s1["qualifying_org_ids"]),
                    "statistical_confidence": s1["flags"]["statistical_confidence"],
                    "work_record_awarded": s1["work_record_awarded"],
                },
                "2_fabricated_contributor_measurement": {
                    "evidence_level": s2["evidence_level"],
                    "preliminary_claims": len(s2["preliminary_contributor_claims"]),
                    "outcome": s2["outcome"],
                },
                "3_conflicting_independent_measurements": {
                    "evidence_level": s3["evidence_level"],
                    "outcome": s3["outcome"],
                    "conflicting_evidence": s3["flags"]["conflicting_evidence"],
                },
                "4_invalid_numerical_result": {
                    "evidence_level": s4["evidence_level"],
                    "numerical_verification": s4["flags"]["numerical_verification"],
                    "rejected_count": len(s4["rejected_receipts"]),
                },
                "5_degraded_baseline": {
                    "calibration_passed": s5_cal.passed,
                    "review_disposition": s5_cal.review_disposition,
                    "anomaly_flags": list(s5_cal.anomaly_flags),
                },
                "6_duplicate_operator_identities": {
                    "evidence_level": s6["evidence_level"],
                    "qualifying_operators": len(s6["qualifying_operator_ids"]),
                    "deduplicated_duplicates": len(s6["deduplicated_duplicates"]),
                },
                "7_expired_benchmark_manifest": {
                    "rejected": s7_rejected,
                    "reason": s7_reason,
                },
                "8_revoked_measurement": {
                    "before_level": s8_before["evidence_level"],
                    "after_level": s8_after["evidence_level"],
                    "revoked_evidence": s8_after["flags"]["revoked_evidence"],
                    "revoked_history_count": len(s8_after["revoked_receipts"]),
                },
                "9_hardware_specific_regression": {
                    "h100_level": s9_h100["evidence_level"],
                    "h100_outcome": s9_h100["outcome"],
                    "rtx3090_level": s9_3090["evidence_level"],
                    "rtx3090_outcome": s9_3090["outcome"],
                    "separate_boards": len(s9_boards["boards"]),
                    "work_record_awarded": s9_h100["work_record_awarded"] or s9_3090["work_record_awarded"],
                },
            },
        }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m bench.scenarios",
        description="Run the 9-scenario DEV FIXTURE GPU integrity suite (CPU-only, ephemeral keys).",
    )
    parser.add_argument("--json", action="store_true", help="Emit structured JSON output")
    args = parser.parse_args(argv)

    result = run_all_scenarios()
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(result["banner"])
        print(f"Disclaimer: {result['disclaimer']}")
        print("-" * 72)
        for name, data in result["scenarios"].items():
            summary = ", ".join(f"{k}={v}" for k, v in data.items())
            print(f"[{name}] {summary}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
