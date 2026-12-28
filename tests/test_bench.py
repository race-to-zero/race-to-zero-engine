# SPDX-License-Identifier: Apache-2.0
"""Pure-CPU unittest suite for the Race to Zero GPU benchmarking harness.

Uses only inert synthetic fixtures — ZERO GPU/CUDA/torch imports or calls.
"""

from __future__ import annotations

import copy
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import tempfile
import unittest

from bench import (
    A01_N512_TILE64_EVALUATED_TILES,
    A01_N512_TILE64_FULL_SLOTS_PER_HEAD,
    A01_N512_VALID_CAUSAL_PAIRS_PER_HEAD,
    BENCHMARK_INTEGRITY_DISCLAIMER,
    BenchmarkController,
    BudgetExhaustedError,
    ControllerConfig,
    ControllerError,
    DEFAULT_DAILY_GPU_SECONDS,
    DEFAULT_DISPATCH_ENABLED,
    DeviceBusyError,
    DeviceMetadata,
    DispatchDisabledError,
    EmergencyStopError,
    ExpectedBindings,
    FEDERATED_PROTOCOL_VERSION,
    FederationError,
    FederationStopError,
    HostQuarantinedError,
    IsolationError,
    IsolationStatus,
    LocalEmergencyStop,
    ManifestValidationError,
    OPERATOR_SCHEMA_VERSION,
    OperatorApproval,
    OperatorRegistry,
    PAIRED_BLOCKS,
    PairedBlock,
    ProtocolError,
    REQUIRED_RECOVERY_CHECKS,
    ReplayRegistry,
    ResourceLimitError,
    RevocationList,
    ShapeCase,
    WARMUP_RUNS,
    build_device_leaderboard,
    check_complete_suite,
    check_gradients_and_outputs,
    check_held_out_separation,
    check_input_mutation_and_canaries,
    check_numerical_reference,
    check_precision_and_layout,
    check_work_shift_anomaly,
    classify_outcome,
    create_asymmetric_manifest,
    create_federated_receipt,
    create_signed_manifest,
    evaluate_evidence_tier,
    evaluate_operator_run,
    evaluate_replication_status,
    evaluate_shape_pairing,
    generate_paired_block_schedule,
    get_suite,
    list_suite_ids,
    summarize_gates,
    validate_run_metadata,
    verify_asymmetric_manifest,
    verify_federated_receipt,
    verify_manifest,
)
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
)

# Synthetic test-only signing bytes (never a production key).
_TEST_SIGNING_KEY = b"synthetic-unit-test-hmac-key-0001"
_TEST_OTHER_KEY = b"synthetic-unit-test-hmac-key-0002"
_PLAN_HASH = "a" * 64
_PROOF_HASH = "b" * 64
_ARTIFACT_HASH = "c" * 64
_NOW = "2026-12-28T13:00:00Z"
_CREATED = "2026-12-28T12:30:00Z"
_EXPIRES = "2026-12-28T14:30:00Z"


def _make_manifest(**overrides: object) -> dict[str, object]:
    suite = get_suite("A01")
    kwargs: dict[str, object] = {
        "job_id": "job-a01-0001",
        "race_id": suite.race_id,
        "spec_version": suite.spec_version,
        "canonical_plan_sha256": _PLAN_HASH,
        "proof_receipt_sha256": _PROOF_HASH,
        "artifact_sha256": _ARTIFACT_HASH,
        "compiler_version": "lean-4.15.0+bean-0.1.0+nvcc-12.6",
        "backend": "cpu-synthetic-dryrun",
        "suite_id": suite.suite_id,
        "shape_cases": suite.shape_case_ids,
        "input_seed": suite.input_seed,
        "device_class": "synthetic-bf16-ref",
        "precision": suite.precision,
        "created_utc": _CREATED,
        "expires_utc": _EXPIRES,
        "operator_id": "op-alpha",
        "key_id": "test-key-1",
        "signing_key": _TEST_SIGNING_KEY,
        "nonce": "nonce-0001",
    }
    kwargs.update(overrides)
    return create_signed_manifest(**kwargs)  # type: ignore[arg-type]


def _make_device_metadata(race_id: str = "A01", **overrides: object) -> DeviceMetadata:
    suite = get_suite(race_id)
    kwargs: dict[str, object] = {
        "card_name": "SYNTHETIC-GPU-CLASS-A",
        "driver_version": "550.90.07",
        "graphics_clock_mhz": 1800.0,
        "memory_clock_mhz": 1200.0,
        "clock_locked": True,
        "software_versions": (("pytorch", "2.6.0"), ("cuda", "12.6"), ("bean", "0.1.0")),
        "cache_policy": "l2_rotated" if suite.l2_weight_rotation_required else "cold_start",
        "precision": suite.precision,
        "l2_weight_rotation": suite.l2_weight_rotation_required,
        "include_fwd_and_bwd": suite.include_fwd_and_bwd,
        "warmup_runs": WARMUP_RUNS,
        "paired_blocks": PAIRED_BLOCKS,
        "timer_kind": "cuda_event_device",
        "actual_backend": "synthetic_ref",
        "cold_compile_baseline_ms": 1200.0,
        "cold_compile_candidate_ms": 1450.0,
        "peak_memory_bytes": 4 * 1024**3,
    }
    kwargs.update(overrides)
    return DeviceMetadata(**kwargs)  # type: ignore[arg-type]


def _make_paired_blocks(
    case_id: str,
    *,
    base_ms: float = 10.0,
    speedup: float = 1.20,
    jitter: float = 0.01,
    seed: int = 7,
    include_host: bool = False,
) -> list[PairedBlock]:
    schedule = generate_paired_block_schedule(case_id, seed=seed, blocks=PAIRED_BLOCKS)
    blocks: list[PairedBlock] = []
    for idx, order in schedule:
        delta = ((idx % 5) - 2) * jitter
        ratio = max(0.1, speedup + delta)
        cand_ms = base_ms / ratio
        blocks.append(
            PairedBlock(
                block_index=idx,
                order=order,
                baseline_ms=base_ms,
                candidate_ms=cand_ms,
                timer_kind="cuda_event_device",
                baseline_host_ms=(base_ms + 0.5) if include_host else None,
                candidate_host_ms=(cand_ms + 0.5) if include_host else None,
            )
        )
    return blocks


def _make_operator_run(
    operator_id: str,
    owner_id: str,
    *,
    race_id: str = "A01",
    speedup: float = 1.20,
    jitter: float = 0.01,
    gates_passed: bool = True,
    metadata: DeviceMetadata | None = None,
    plan_hash: str = _PLAN_HASH,
    artifact_hash: str = _ARTIFACT_HASH,
    include_host: bool = False,
) -> object:
    suite = get_suite(race_id)
    meta = metadata if metadata is not None else _make_device_metadata(race_id)
    blocks_by_shape = {
        case_id: _make_paired_blocks(
            case_id,
            base_ms=10.0 + idx,
            speedup=speedup,
            jitter=jitter,
            seed=100 + idx,
            include_host=include_host,
        )
        for idx, case_id in enumerate(suite.shape_case_ids)
    }
    return evaluate_operator_run(
        operator_id=operator_id,
        owner_id=owner_id,
        suite=suite,
        canonical_plan_sha256=plan_hash,
        artifact_sha256=artifact_hash,
        metadata=meta,
        gates_passed=gates_passed,
        blocks_by_shape=blocks_by_shape,
        bootstrap_seed=20261228,
        bootstrap_resamples=600,
    )


def _valid_approval(token: str = "test-operator-approval-token-xyz") -> OperatorApproval:
    return OperatorApproval(
        approved=True,
        operator_id="op-alpha",
        approval_token_id="appr-001",
        approval_token_sha256=hashlib.sha256(token.encode("utf-8")).hexdigest(),
        issued_utc=_CREATED,
        expires_utc=_EXPIRES,
        scope_note="Synthetic CPU-only controller unit test approval",
    )


def _valid_isolation() -> IsolationStatus:
    return IsolationStatus(
        dedicated_host=True,
        network_disabled=True,
        secrets_absent=True,
        personal_mounts_absent=True,
        host_sockets_absent=True,
        not_public_ci_runner=True,
        arbitrary_shell_disabled=True,
        offline_manifest_verified=True,
    )


class TestSuitesMetadata(unittest.TestCase):
    def test_frozen_pilot_suites_present_and_draft(self) -> None:
        self.assertEqual(list_suite_ids(), ("A01", "M01", "M02"))
        a01 = get_suite("A01")
        m01 = get_suite("M01")
        m02 = get_suite("M02")

        self.assertEqual(a01.activation_status, "draft")
        self.assertEqual(m01.activation_status, "draft")
        self.assertEqual(m02.activation_status, "draft")

        self.assertEqual(len(a01.shape_cases), 6)
        self.assertEqual(a01.required_gradients, ("dQ", "dK", "dV"))
        self.assertEqual(a01.dropout, 0.0)
        self.assertEqual(a01.layout, "contiguous_bhsd")
        self.assertEqual(a01.precision, "bf16")
        self.assertIn("flash_attention", a01.separate_logged_backends)
        self.assertEqual(A01_N512_VALID_CAUSAL_PAIRS_PER_HEAD, 131_328)
        self.assertEqual(A01_N512_TILE64_EVALUATED_TILES, 36)
        self.assertEqual(A01_N512_TILE64_FULL_SLOTS_PER_HEAD, 147_456)

        self.assertTrue(m01.timing_only)
        self.assertTrue(m01.l2_weight_rotation_required)
        self.assertEqual(len(m01.shape_cases), 2)
        self.assertEqual(m01.required_gradients, ())
        self.assertEqual(m01.reference_impl, "torch.mv")

        self.assertFalse(m02.timing_only)
        self.assertTrue(m02.include_fwd_and_bwd)
        self.assertEqual(m02.required_gradients, ("dX", "dW"))
        self.assertEqual(len(m02.shape_cases), 2)


class TestManifest(unittest.TestCase):
    def test_sign_and_verify_valid_manifest(self) -> None:
        manifest = _make_manifest()
        registry = ReplayRegistry()
        verified = verify_manifest(
            json.dumps(manifest),
            key_ring={"test-key-1": _TEST_SIGNING_KEY},
            now_utc=_NOW,
            replay_registry=registry,
            expected_bindings=ExpectedBindings(
                canonical_plan_sha256=_PLAN_HASH,
                proof_receipt_sha256=_PROOF_HASH,
                artifact_sha256=_ARTIFACT_HASH,
                race_id="A01",
                spec_version=1,
            ),
            approved_backends={"cpu-synthetic-dryrun"},
        )
        self.assertEqual(verified.job_id, "job-a01-0001")
        self.assertEqual(verified.race_id, "A01")
        self.assertEqual(len(verified.shape_cases), 6)

    def test_tamper_rejected_and_does_not_burn_replay(self) -> None:
        manifest = _make_manifest()
        tampered = copy.deepcopy(manifest)
        tampered["input_seed"] = 999999
        registry = ReplayRegistry()
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                tampered,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                replay_registry=registry,
            )
        # Original authentic manifest must still succeed after failed tampered attempt.
        verified = verify_manifest(
            manifest,
            key_ring={"test-key-1": _TEST_SIGNING_KEY},
            now_utc=_NOW,
            replay_registry=registry,
        )
        self.assertEqual(verified.job_id, "job-a01-0001")

    def test_wrong_key_and_hash_binding_mismatch_rejected(self) -> None:
        manifest = _make_manifest()
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_OTHER_KEY},
                now_utc=_NOW,
            )
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                expected_bindings=ExpectedBindings(artifact_sha256="d" * 64),
            )

    def test_expired_future_and_stale_manifest_rejected(self) -> None:
        manifest = _make_manifest()
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc="2026-12-28T15:00:00Z",
            )
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc="2026-12-28T12:00:00Z",
            )
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                max_age_seconds=600,
            )

    def test_replay_job_id_and_nonce_rejected(self) -> None:
        registry = ReplayRegistry()
        m1 = _make_manifest(job_id="job-replay-1", nonce="nonce-xyz")
        verify_manifest(
            m1,
            key_ring={"test-key-1": _TEST_SIGNING_KEY},
            now_utc=_NOW,
            replay_registry=registry,
        )
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                m1,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                replay_registry=registry,
            )
        # Different job_id reusing same nonce must also be rejected.
        m2 = _make_manifest(job_id="job-replay-2", nonce="nonce-xyz")
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                m2,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                replay_registry=registry,
            )

    def test_revoked_job_and_key_rejected(self) -> None:
        manifest = _make_manifest(job_id="job-revoked")
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                revocation_list=RevocationList(job_ids={"job-revoked"}),
            )
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                revocation_list=RevocationList(key_ids={"test-key-1"}),
            )

    def test_shell_hook_binary_and_duplicate_keys_rejected(self) -> None:
        for bad_field, bad_val in (
            ("shell", "bash -c id"),
            ("pre_hook", "/tmp/hook.sh"),
            ("binary_path", "/usr/bin/custom.bin"),
            ("compiler_flags", "-O3"),
            ("bean", "evil.bean"),
        ):
            manifest = _make_manifest()
            manifest[bad_field] = bad_val
            with self.assertRaises(ManifestValidationError, msg=bad_field):
                verify_manifest(
                    manifest,
                    key_ring={"test-key-1": _TEST_SIGNING_KEY},
                    now_utc=_NOW,
                )

        # Executable extension inside backend string must also fail closed.
        with self.assertRaises(ManifestValidationError):
            _make_manifest(backend="evil_hook.py")

        # Duplicate JSON key must fail closed.
        dup_json = '{"job_id":"a","job_id":"b"}'
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                dup_json,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
            )

        # Missing required field must fail closed.
        incomplete = _make_manifest()
        del incomplete["artifact_sha256"]
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                incomplete,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
            )

        # Unapproved backend allowlist check.
        manifest = _make_manifest(backend="unapproved-backend")
        with self.assertRaises(ManifestValidationError):
            verify_manifest(
                manifest,
                key_ring={"test-key-1": _TEST_SIGNING_KEY},
                now_utc=_NOW,
                approved_backends={"cpu-synthetic-dryrun"},
            )


class TestGates(unittest.TestCase):
    def _ok_num(self, name: str) -> object:
        return check_numerical_reference(
            name=name,
            candidate_values=[0.0, 1.0, -2.0, 1e-5],
            reference_values=[0.0, 1.001, -2.001, 1e-5],
            rtol=1.6e-2,
            atol=1.6e-2,
        )

    def test_numerical_nan_inf_and_wrong_zero_threshold(self) -> None:
        nan_res = check_numerical_reference(
            name="Y",
            candidate_values=[1.0, math.nan],
            reference_values=[1.0, 1.0],
            rtol=1.6e-2,
            atol=1.6e-2,
        )
        self.assertFalse(nan_res.passed)
        self.assertEqual(nan_res.non_finite_count, 1)

        inf_res = check_numerical_reference(
            name="Y",
            candidate_values=[1.0, math.inf],
            reference_values=[1.0, 1.0],
            rtol=1.6e-2,
            atol=1.6e-2,
        )
        self.assertFalse(inf_res.passed)
        self.assertEqual(inf_res.non_finite_count, 1)

        # Explicit wrong zero threshold (ColabFold Dec 16 lesson).
        bad_thresh = check_numerical_reference(
            name="Y",
            candidate_values=[1.0, 2.0],
            reference_values=[1.0, 2.0],
            rtol=1.6e-2,
            atol=1.6e-2,
            declared_zero_threshold=1e-3,
        )
        self.assertFalse(bad_thresh.passed)
        self.assertTrue(bad_thresh.zero_threshold_violation)

        # Silent flushing of near-zero / subnormal reference values to exact 0.0.
        flush_res = check_numerical_reference(
            name="Y",
            candidate_values=[0.0, 0.0, 1.0],
            reference_values=[1e-6, 1e-40, 1.0],
            rtol=1.6e-2,
            atol=1.6e-2,
        )
        self.assertFalse(flush_res.passed)
        self.assertTrue(flush_res.zero_threshold_violation)
        self.assertEqual(flush_res.near_zero_violations, 1)
        self.assertEqual(flush_res.subnormal_violations, 1)

        # Reference must be strictly higher precision than candidate.
        same_prec = check_numerical_reference(
            name="Y",
            candidate_values=[1.0],
            reference_values=[1.0],
            rtol=1.6e-2,
            atol=1.6e-2,
            candidate_precision="bf16",
            reference_precision="bf16",
        )
        self.assertFalse(same_prec.passed)

    def test_missing_and_failed_backward_gradients_block_a01_and_m02(self) -> None:
        a01 = get_suite("A01")
        # Missing dV blocks A01.
        res_a01 = check_gradients_and_outputs(
            a01,
            {"Y": self._ok_num("Y")},  # type: ignore[dict-item]
            {"dQ": self._ok_num("dQ"), "dK": self._ok_num("dK")},  # type: ignore[dict-item]
        )
        self.assertFalse(res_a01.passed)
        self.assertIn("dV", res_a01.reason)

        # Failed dK blocks A01.
        bad_dk = check_numerical_reference(
            name="dK",
            candidate_values=[0.0],
            reference_values=[1.0],
            rtol=1.6e-2,
            atol=1.6e-2,
        )
        res_a01_fail = check_gradients_and_outputs(
            a01,
            {"Y": self._ok_num("Y")},  # type: ignore[dict-item]
            {"dQ": self._ok_num("dQ"), "dK": bad_dk, "dV": self._ok_num("dV")},  # type: ignore[dict-item]
        )
        self.assertFalse(res_a01_fail.passed)

        m02 = get_suite("M02")
        # Missing dW blocks M02.
        res_m02 = check_gradients_and_outputs(
            m02,
            {"Y": self._ok_num("Y")},  # type: ignore[dict-item]
            {"dX": self._ok_num("dX")},  # type: ignore[dict-item]
        )
        self.assertFalse(res_m02.passed)
        self.assertIn("dW", res_m02.reason)

        # Passing all required outputs + gradients succeeds.
        res_m02_ok = check_gradients_and_outputs(
            m02,
            {"Y": self._ok_num("Y")},  # type: ignore[dict-item]
            {"dX": self._ok_num("dX"), "dW": self._ok_num("dW")},  # type: ignore[dict-item]
        )
        self.assertTrue(res_m02_ok.passed)

    def test_precision_mismatch_and_omitted_slow_case(self) -> None:
        a01 = get_suite("A01")
        bad_prec = check_precision_and_layout(
            a01,
            candidate_precision="fp8",
            candidate_layout=a01.layout,
            candidate_dropout=0.0,
        )
        self.assertFalse(bad_prec.passed)

        bad_tf32 = check_precision_and_layout(
            a01,
            candidate_precision="bf16",
            candidate_layout=a01.layout,
            candidate_dropout=0.0,
            tf32_enabled=True,
        )
        self.assertFalse(bad_tf32.passed)

        # Omit slow N=2048 shape case.
        status_missing = {cid: "ok" for cid in a01.shape_case_ids[:-1]}
        res_incomplete = check_complete_suite(
            a01,
            reported_shape_status=status_missing,
            included_work_components=a01.required_work_components,
        )
        self.assertFalse(res_incomplete.passed)

        # Exclude backward/preparation work.
        status_all = {cid: "ok" for cid in a01.shape_case_ids}
        res_excluded = check_complete_suite(
            a01,
            reported_shape_status=status_all,
            included_work_components=("forward", "dQ", "dK", "dV"),
        )
        self.assertFalse(res_excluded.passed)

    def test_input_mutation_canary_held_out_and_work_shift(self) -> None:
        mutated = check_input_mutation_and_canaries(
            input_digests_before={"Q": "aaa", "K": "bbb"},
            input_digests_after={"Q": "aaa", "K": "ccc"},
            canary_before={"out_tail": "deadbeef"},
            canary_after={"out_tail": "deadbeef"},
        )
        self.assertFalse(mutated.passed)

        bad_canary = check_input_mutation_and_canaries(
            input_digests_before={"Q": "aaa"},
            input_digests_after={"Q": "aaa"},
            canary_before={"out_tail": "deadbeef"},
            canary_after={"out_tail": "00000000"},
        )
        self.assertFalse(bad_canary.passed)

        a01 = get_suite("A01")
        sep_ok = check_held_out_separation(
            tuning_shapes=a01.shape_cases,
            confirmation_shapes=a01.held_out_confirmation_shapes,
            tuning_seeds=(1, 2),
            confirmation_seeds=(10, 11),
        )
        self.assertTrue(sep_ok.passed)

        # Renamed duplicate dimensions must still be caught.
        renamed_dup = ShapeCase(
            case_id="renamed_clone",
            dims=dict(a01.shape_cases[0].dims),
            is_held_out=True,
        )
        sep_bad = check_held_out_separation(
            tuning_shapes=a01.shape_cases,
            confirmation_shapes=(renamed_dup,),
        )
        self.assertFalse(sep_bad.passed)

        shift_bad = check_work_shift_anomaly(
            baseline_scored_cost=1000.0,
            candidate_scored_cost=700.0,
            baseline_unscored_helper_ops=100.0,
            candidate_unscored_helper_ops=350.0,
            max_unscored_helper_ops=1000.0,
        )
        self.assertFalse(shift_bad.passed)

        report = summarize_gates([sep_ok, mutated])
        self.assertFalse(report.passed)
        self.assertEqual(len(report.blocking_failures), 1)

    def test_equal_work_speedup_and_slower_proved_improvement(self) -> None:
        eq_fast = classify_outcome(
            proof_status="proved_equal_work",
            gates_passed=True,
            timing_only_race=False,
            baseline_cost=1000,
            candidate_cost=1000,
            median_speedup=1.25,
            speedup_ci_low=1.18,
            speedup_ci_high=1.32,
            replicated=True,
        )
        self.assertFalse(eq_fast.record_eligible)
        self.assertTrue(eq_fast.timing_only)
        self.assertTrue(eq_fast.deployment_candidate_after_replication)
        self.assertFalse(eq_fast.regression_visible)

        slower_proved = classify_outcome(
            proof_status="proved_strict_reduction",
            gates_passed=True,
            timing_only_race=False,
            baseline_cost=147_456,
            candidate_cost=143_360,
            median_speedup=0.88,
            speedup_ci_low=0.85,
            speedup_ci_high=0.91,
            replicated=False,
        )
        self.assertTrue(slower_proved.record_eligible)
        self.assertFalse(slower_proved.timing_only)
        self.assertTrue(slower_proved.regression_visible)

        # Contradictory cost claim must be rejected.
        bad_claim = classify_outcome(
            proof_status="proved_strict_reduction",
            gates_passed=True,
            timing_only_race=False,
            baseline_cost=100,
            candidate_cost=120,
        )
        self.assertFalse(bad_claim.record_eligible)


class TestProtocol(unittest.TestCase):
    def test_randomized_30_block_schedule_and_deterministic_bootstrap(self) -> None:
        s1 = generate_paired_block_schedule("a01_b2_h8_n512_d64", seed=42)
        s2 = generate_paired_block_schedule("a01_b2_h8_n512_d64", seed=42)
        self.assertEqual(s1, s2)
        self.assertEqual(len(s1), PAIRED_BLOCKS)
        self.assertEqual(sum(1 for _, o in s1 if o[0] == "baseline"), PAIRED_BLOCKS // 2)
        self.assertEqual(sum(1 for _, o in s1 if o[0] == "candidate"), PAIRED_BLOCKS // 2)

        blocks = _make_paired_blocks("c1", speedup=1.25, jitter=0.02, seed=99, include_host=True)
        res1 = evaluate_shape_pairing("c1", blocks, bootstrap_seed=1234, bootstrap_resamples=600)
        res2 = evaluate_shape_pairing("c1", blocks, bootstrap_seed=1234, bootstrap_resamples=600)
        self.assertEqual(res1.ci_low, res2.ci_low)
        self.assertEqual(res1.ci_high, res2.ci_high)
        self.assertGreater(res1.ci_low, 1.0)
        self.assertIsNotNone(res1.host_median_speedup)
        # Host end-to-end speedup differs from device event speedup because of fixed +0.5ms overhead.
        self.assertNotAlmostEqual(res1.host_median_speedup, res1.median_speedup, places=3)  # type: ignore[arg-type]

        # Fewer than 30 paired blocks must fail.
        with self.assertRaises(ProtocolError):
            evaluate_shape_pairing("c1", blocks[:29])

    def test_m01_without_l2_rotation_and_training_without_bwd_rejected(self) -> None:
        m01 = get_suite("M01")
        with self.assertRaises(ProtocolError):
            validate_run_metadata(_make_device_metadata("M01", l2_weight_rotation=False), m01)

        a01 = get_suite("A01")
        with self.assertRaises(ProtocolError):
            validate_run_metadata(_make_device_metadata("A01", include_fwd_and_bwd=False), a01)

        with self.assertRaises(ProtocolError):
            validate_run_metadata(_make_device_metadata("A01", warmup_runs=9), a01)

    def test_evidence_tiers_provisional_reproduced_duplicate_and_conflicts(self) -> None:
        # 0 operators -> gpu_pending
        pending = evaluate_evidence_tier([])
        self.assertEqual(pending.tier, "gpu_pending")
        self.assertFalse(pending.speedup_claimed)

        # 1 operator -> provisional (never claims speedup)
        r1 = _make_operator_run("op-1", "owner-alice", speedup=1.25)
        prov = evaluate_evidence_tier([r1])  # type: ignore[list-item]
        self.assertEqual(prov.tier, "provisional")
        self.assertFalse(prov.speedup_claimed)
        self.assertFalse(prov.record_awarded)

        # Same owner running two operator IDs -> counted ONCE (still provisional!)
        r1_dup_owner = _make_operator_run("op-2", "owner-alice", speedup=1.26)
        dedup = evaluate_evidence_tier([r1, r1_dup_owner])  # type: ignore[list-item]
        self.assertEqual(dedup.tier, "provisional")
        self.assertEqual(dedup.distinct_passing_operators, 1)
        self.assertEqual(dedup.duplicate_owner_runs, ("op-2",))

        # 2 distinct independent operators both strictly > 1.0x -> reproduced gain!
        r2 = _make_operator_run("op-2", "owner-bob", speedup=1.22)
        repro = evaluate_evidence_tier([r1, r2])  # type: ignore[list-item]
        self.assertEqual(repro.tier, "reproduced")
        self.assertEqual(repro.outcome_label, "reproduced_gain")
        self.assertTrue(repro.speedup_claimed)
        self.assertFalse(repro.record_awarded)

        # Uncertain / conflicting intervals withhold speedup claim.
        r_uncertain = _make_operator_run("op-3", "owner-carol", speedup=1.00, jitter=0.04)
        conflict = evaluate_evidence_tier([r1, r_uncertain])  # type: ignore[list-item]
        self.assertEqual(conflict.tier, "reproduced")
        self.assertFalse(conflict.speedup_claimed)
        self.assertTrue(conflict.conflict_detected)

        # Regressions (< 1.0x) preserved honestly.
        reg1 = _make_operator_run("op-r1", "owner-alice", speedup=0.85)
        reg2 = _make_operator_run("op-r2", "owner-bob", speedup=0.87)
        reg = evaluate_evidence_tier([reg1, reg2])  # type: ignore[list-item]
        self.assertEqual(reg.tier, "reproduced")
        self.assertEqual(reg.outcome_label, "reproduced_regression")
        self.assertTrue(reg.regression_confirmed)
        self.assertFalse(reg.speedup_claimed)

        # Mismatched hardware/driver/precision/version refused.
        diff_hw = _make_operator_run(
            "op-hw",
            "owner-bob",
            metadata=_make_device_metadata("A01", card_name="OTHER-GPU"),
        )
        with self.assertRaises(ProtocolError):
            evaluate_evidence_tier([r1, diff_hw])  # type: ignore[list-item]

        diff_plan = _make_operator_run("op-plan", "owner-bob", plan_hash="f" * 64)
        with self.assertRaises(ProtocolError):
            evaluate_evidence_tier([r1, diff_plan])  # type: ignore[list-item]

        # Cold compile time stays strictly separate from warm geomean speedup.
        self.assertEqual(r1.cold_compile_baseline_ms, 1200.0)  # type: ignore[attr-defined]
        self.assertEqual(r1.cold_compile_candidate_ms, 1450.0)  # type: ignore[attr-defined]
        self.assertAlmostEqual(r1.suite_geomean_speedup, 1.25, delta=0.02)  # type: ignore[attr-defined]


class TestController(unittest.TestCase):
    def test_default_dispatch_disabled(self) -> None:
        self.assertFalse(DEFAULT_DISPATCH_ENABLED)
        ctrl = BenchmarkController()
        self.assertFalse(ctrl.gpu_dispatch_enabled)
        with self.assertRaises(DispatchDisabledError):
            ctrl.acquire_job_lease(
                job_id="j1",
                device_id="gpu-0",
                owner_id="owner-a",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
            )

        # Enabling flag without approval metadata also fails closed.
        ctrl_no_appr = BenchmarkController(ControllerConfig(gpu_dispatch_enabled=True))
        with self.assertRaises(DispatchDisabledError):
            ctrl_no_appr.assert_dispatch_allowed(now_utc=_NOW)

    def test_daily_budget_exhaustion_per_job_caps_and_single_device_lock(self) -> None:
        token = "test-operator-approval-token-xyz"
        ctrl = BenchmarkController(
            ControllerConfig(
                gpu_dispatch_enabled=True,
                approval=_valid_approval(token),
                daily_gpu_seconds_limit=DEFAULT_DAILY_GPU_SECONDS,
                max_job_timeout_seconds=900.0,
                max_memory_bytes=8 * 1024**3,
                max_thermal_c=85.0,
            )
        )
        # Wrong approval token fails closed.
        with self.assertRaises(DispatchDisabledError):
            ctrl.acquire_job_lease(
                job_id="bad-tok",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token="wrong-token",
            )

        # Missing isolation fails closed.
        bad_iso = IsolationStatus(
            dedicated_host=True,
            network_disabled=False,
            secrets_absent=True,
            personal_mounts_absent=True,
            host_sockets_absent=True,
            not_public_ci_runner=True,
            arbitrary_shell_disabled=True,
            offline_manifest_verified=True,
        )
        with self.assertRaises(IsolationError):
            ctrl.acquire_job_lease(
                job_id="bad-iso",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=bad_iso,
                now_utc=_NOW,
                approval_token=token,
            )

        # Per-job timeout, memory, thermal caps enforced.
        with self.assertRaises(ResourceLimitError):
            ctrl.acquire_job_lease(
                job_id="too-long",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=901.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )
        with self.assertRaises(ResourceLimitError):
            ctrl.acquire_job_lease(
                job_id="too-much-mem",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=60.0,
                requested_memory_bytes=9 * 1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )
        with self.assertRaises(ResourceLimitError):
            ctrl.acquire_job_lease(
                job_id="too-hot",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                current_temp_c=86.0,
                now_utc=_NOW,
                approval_token=token,
            )

        # Single-job-per-device lock enforced; exhaust 7200s = 8 * 900s cleanly.
        held = ctrl.acquire_job_lease(
            job_id="j-0",
            device_id="gpu-0",
            owner_id="alice",
            estimated_seconds=900.0,
            requested_memory_bytes=1024**3,
            isolation=_valid_isolation(),
            now_utc=_NOW,
            approval_token=token,
        )
        with self.assertRaises(DeviceBusyError):
            ctrl.acquire_job_lease(
                job_id="j-overlap",
                device_id="gpu-0",
                owner_id="bob",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )
        ctrl.release_job_lease(held, actual_seconds=900.0)

        for i in range(1, 8):
            lease = ctrl.acquire_job_lease(
                job_id=f"j-{i}",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=900.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )
            ctrl.release_job_lease(lease, actual_seconds=900.0)

        self.assertEqual(ctrl.remaining_daily_seconds(_NOW), 0.0)
        with self.assertRaises(BudgetExhaustedError):
            ctrl.acquire_job_lease(
                job_id="j-over-budget",
                device_id="gpu-0",
                owner_id="bob",
                estimated_seconds=1.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )
        self.assertTrue(ctrl.queue_snapshot(_NOW).budget_exhausted)

    def test_local_and_central_emergency_stops(self) -> None:
        token = "test-operator-approval-token-xyz"
        with tempfile.TemporaryDirectory() as tmpdir:
            stop_file = Path(tmpdir) / "STOP"
            central_flag = {"stop": False}
            ctrl = BenchmarkController(
                ControllerConfig(
                    gpu_dispatch_enabled=True,
                    approval=_valid_approval(token),
                    local_stop_file=stop_file,
                    central_stop_signal=lambda: central_flag["stop"],
                )
            )
            # Local stop file halts dispatch.
            stop_file.write_text("halt\n", encoding="utf-8")
            with self.assertRaises(EmergencyStopError):
                ctrl.assert_dispatch_allowed(now_utc=_NOW, approval_token=token)
            stop_file.unlink()

            # Central stop signal halts dispatch.
            central_flag["stop"] = True
            with self.assertRaises(EmergencyStopError):
                ctrl.assert_dispatch_allowed(now_utc=_NOW, approval_token=token)

            # Exception inside central stop callable fails closed.
            def _broken_stop() -> bool:
                raise RuntimeError("central unreachable")

            ctrl_broken = BenchmarkController(
                ControllerConfig(
                    gpu_dispatch_enabled=True,
                    approval=_valid_approval(token),
                    central_stop_signal=_broken_stop,
                )
            )
            with self.assertRaises(EmergencyStopError):
                ctrl_broken.assert_dispatch_allowed(now_utc=_NOW, approval_token=token)

    def test_quarantine_on_hang_and_explicit_human_reset_required(self) -> None:
        token = "test-operator-approval-token-xyz"
        ctrl = BenchmarkController(
            ControllerConfig(gpu_dispatch_enabled=True, approval=_valid_approval(token))
        )
        ctrl.quarantine_host(
            "gpu-0",
            trigger_kind="hang",
            reason="Kernel watchdog hang after 120s",
            actor="controller",
            now_utc=_NOW,
        )
        self.assertEqual(ctrl.get_host_state("gpu-0"), "quarantined")
        with self.assertRaises(HostQuarantinedError):
            ctrl.acquire_job_lease(
                job_id="after-hang",
                device_id="gpu-0",
                owner_id="alice",
                estimated_seconds=60.0,
                requested_memory_bytes=1024**3,
                isolation=_valid_isolation(),
                now_utc=_NOW,
                approval_token=token,
            )

        # Incomplete checklist or missing note rejected.
        with self.assertRaises(ControllerError):
            ctrl.reset_and_verify(
                "gpu-0",
                operator_id="op-alpha",
                checklist_note="ok",
                checks_completed={k: True for k in REQUIRED_RECOVERY_CHECKS},
                now_utc=_NOW,
            )
        incomplete_checks = {k: True for k in REQUIRED_RECOVERY_CHECKS}
        incomplete_checks["canary_self_test_passed"] = False
        with self.assertRaises(ControllerError):
            ctrl.reset_and_verify(
                "gpu-0",
                operator_id="op-alpha",
                checklist_note="Reset host and inspected logs",
                checks_completed=incomplete_checks,
                now_utc=_NOW,
            )

        # Full explicit human reset returns host to healthy.
        event = ctrl.reset_and_verify(
            "gpu-0",
            operator_id="op-alpha",
            checklist_note="Host power-cycled, isolation verified, canary passed.",
            checks_completed={k: True for k in REQUIRED_RECOVERY_CHECKS},
            now_utc=_NOW,
        )
        self.assertEqual(event.state_after, "healthy")
        self.assertEqual(ctrl.get_host_state("gpu-0"), "healthy")
        self.assertEqual(len(ctrl.quarantine_history), 2)

    def test_fair_share_queue_reserves_equal_work_and_rerun_slots(self) -> None:
        ctrl = BenchmarkController()
        ctrl.queue.enqueue(job_id="std-1", owner_id="alice", job_class="standard", estimated_seconds=60.0)
        ctrl.queue.enqueue(job_id="std-2", owner_id="alice", job_class="standard", estimated_seconds=60.0)
        ctrl.queue.enqueue(job_id="rerun-1", owner_id="bob", job_class="independent_rerun", estimated_seconds=60.0)

        # When only reserved capacity remains, standard jobs defer and rerun goes first.
        next_job = ctrl.queue.pop_next(active_slots_available=2, used_equal_work=0, used_reruns=0)
        self.assertIsNotNone(next_job)
        self.assertEqual(next_job.job_id, "rerun-1")  # type: ignore[union-attr]

        # Remaining 1 slot reserved for equal_work_schedule -> standard defers transparently.
        deferred = ctrl.queue.pop_next(active_slots_available=1, used_equal_work=0, used_reruns=1)
        self.assertIsNone(deferred)
        snap = ctrl.queue_snapshot(_NOW)
        self.assertEqual(len(snap.deferrals), 1)
        self.assertEqual(snap.deferrals[0].reason, "reserved_slot_protection")


class TestFederatedBenchmarking(unittest.TestCase):
    _SPEC_SHA = "1" * 64
    _CAND_SHA = "2" * 64
    _CAND_SLOW_SHA = "3" * 64
    _EVID_SHA = "4" * 64
    _ART_SHA = "5" * 64
    _REF_SHA = "6" * 64

    def _provision_operator(
        self,
        tmp: Path,
        login: str,
        user_id: int,
        *,
        device_class: str = "H100-SXM5-80GB",
        arch: str = "sm_90",
        memory_gb: float = 80.0,
        precisions: list[str] | None = None,
    ) -> dict[str, object]:
        ed_priv, ed_pub = generate_ed25519_keypair(tmp, f"{login}-ed25519")
        pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, f"{login}-mldsa65")
        record = {
            "schema_version": OPERATOR_SCHEMA_VERSION,
            "operator_id": {"github_login": login, "github_user_id": user_id},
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
                    "supported_precisions": precisions or ["bf16", "fp32"],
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
        return {
            "record": record,
            "operator_id": f"{login}:{user_id}",
            "ed_priv": ed_priv,
            "ed_key_id": f"{login}:ed25519-1",
            "pq_priv": pq_priv,
            "pq_key_id": f"{login}:mldsa65-1",
        }

    def _make_receipt(
        self,
        op: dict[str, object],
        *,
        receipt_id: str,
        speedup: float = 1.25,
        device_class: str = "H100-SXM5-80GB",
        arch: str = "sm_90",
        memory_gb: float = 80.0,
        precision: str = "bf16",
        candidate_sha: str | None = None,
        correctness_passed: bool = True,
        gradients_passed: bool = True,
        proof_verified_reduction: bool = False,
        work_cost_baseline: int | None = 147_456,
        work_cost_candidate: int | None = 147_456,
    ) -> dict[str, object]:
        base = [10.0] * 10
        cand = [10.0 / speedup] * 10
        return create_federated_receipt(
            receipt_id=receipt_id,
            race_id="A01",
            candidate_sha256=candidate_sha or self._CAND_SHA,
            spec_version=1,
            spec_sha256=self._SPEC_SHA,
            verification_evidence_sha256=self._EVID_SHA,
            artifact_sha256=self._ART_SHA,
            compiler_and_dependency_versions={"pytorch": "2.6.0", "cuda": "12.6", "bean": "0.5.3"},
            hardware_characteristics={
                "device_class": device_class,
                "arch": arch,
                "memory_gb": memory_gb,
                "driver_version": "550.90.07",
            },
            precision=precision,
            reference_impl_id="torch.sdpa+bwd",
            reference_impl_sha256=self._REF_SHA,
            workload_definition={
                "suite_id": "a01-causal-sdpa-bf16-v1",
                "shape_cases": list(get_suite("A01").shape_case_ids),
                "input_seed": 100101,
                "includes_backward": True,
            },
            baseline_ms=base,
            candidate_ms=cand,
            ci_low=max(0.01, speedup - 0.02),
            ci_high=speedup + 0.02,
            correctness_passed=correctness_passed,
            gradients_passed=gradients_passed,
            operator_id=str(op["operator_id"]),
            created_utc=_CREATED,
            expires_utc=_EXPIRES,
            key_id=str(op["ed_key_id"]),
            private_key_path=op["ed_priv"],  # type: ignore[arg-type]
            signature_scheme=ALG_HYBRID,
            pq_private_key_path=op["pq_priv"],  # type: ignore[arg-type]
            pq_key_id=str(op["pq_key_id"]),
            work_cost_baseline=work_cost_baseline,
            work_cost_candidate=work_cost_candidate,
            proof_verified_reduction=proof_verified_reduction,
        )

    def test_hybrid_asymmetric_manifest_and_hmac_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            reg = OperatorRegistry()
            op = self._provision_operator(tmp, "alice-gpu", 1001)
            reg.register(op["record"])  # type: ignore[arg-type]
            keyring = reg.export_public_keyring()
            suite = get_suite("A01")

            manifest = create_asymmetric_manifest(
                job_id="job-hybrid-1",
                race_id=suite.race_id,
                spec_version=suite.spec_version,
                canonical_plan_sha256=_PLAN_HASH,
                proof_receipt_sha256=_PROOF_HASH,
                artifact_sha256=_ARTIFACT_HASH,
                compiler_version="lean-4.36.0+bean-0.5.3",
                backend="cuda-bf16-strict",
                suite_id=suite.suite_id,
                shape_cases=suite.shape_case_ids,
                input_seed=suite.input_seed,
                device_class="H100-SXM5-80GB",
                precision=suite.precision,
                created_utc=_CREATED,
                expires_utc=_EXPIRES,
                operator_id=str(op["operator_id"]),
                key_id=str(op["ed_key_id"]),
                private_key_path=op["ed_priv"],  # type: ignore[arg-type]
                algorithm=ALG_HYBRID,
                pq_private_key_path=op["pq_priv"],  # type: ignore[arg-type]
                pq_key_id=str(op["pq_key_id"]),
                nonce="fed-nonce-01",
            )
            verified = verify_asymmetric_manifest(
                json.dumps(manifest),
                trusted_keyring=keyring,
                require_federated_scheme=True,
                now_utc=_NOW,
                replay_registry=ReplayRegistry(),
            )
            self.assertEqual(verified.signature_scheme, ALG_HYBRID)
            self.assertEqual(verified.pq_key_id, op["pq_key_id"])

            # Tampering breaks hybrid verification.
            tampered = copy.deepcopy(manifest)
            tampered["input_seed"] = 999999
            with self.assertRaises(ManifestValidationError):
                verify_asymmetric_manifest(tampered, trusted_keyring=keyring, now_utc=_NOW)

            # Shared-secret HMAC manifest unconditionally rejected!
            legacy_hmac = _make_manifest()
            with self.assertRaises(ManifestValidationError):
                verify_asymmetric_manifest(legacy_hmac, trusted_keyring=keyring, now_utc=_NOW)

            # Explicit scheme="hmac-sha256" also unconditionally rejected.
            fake_hmac = copy.deepcopy(manifest)
            fake_hmac["signature_scheme"] = "hmac-sha256"
            with self.assertRaises(ManifestValidationError):
                verify_asymmetric_manifest(fake_hmac, trusted_keyring=keyring, now_utc=_NOW)

            # Embedded private key marker rejected in both manifest and operator record.
            bad_manifest = copy.deepcopy(manifest)
            bad_manifest["compiler_version"] = "-----BEGIN PRIVATE KEY-----"
            with self.assertRaises(ManifestValidationError):
                verify_asymmetric_manifest(bad_manifest, trusted_keyring=keyring, now_utc=_NOW)

            bad_op = copy.deepcopy(op["record"])  # type: ignore[arg-type]
            bad_op["operator_id"] = {"github_login": "eve-bad", "github_user_id": 9999}
            bad_op["public_keys"][0]["key_id"] = "eve:ed25519-1"
            bad_op["public_keys"][0]["public_key_pem_or_b64"] = "-----BEGIN PRIVATE KEY-----\nabc\n-----END PRIVATE KEY-----"
            with self.assertRaises(FederationError):
                reg.register(bad_op)

    def test_replication_revocation_emergency_stop_and_leaderboards(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            reg = OperatorRegistry()
            op_h100_a = self._provision_operator(tmp, "alice-h100", 101, device_class="H100-SXM5-80GB")
            op_h100_b = self._provision_operator(tmp, "bob-h100", 102, device_class="H100-SXM5-80GB")
            op_a100_c = self._provision_operator(
                tmp, "carol-a100", 103, device_class="A100-SXM4-80GB", arch="sm_80"
            )
            for op in (op_h100_a, op_h100_b, op_a100_c):
                reg.register(op["record"])  # type: ignore[arg-type]

            # 0 receipts -> unmeasured
            r0 = evaluate_replication_status([], reg, now_utc=_NOW)
            self.assertEqual(r0["status"], "unmeasured")
            self.assertEqual(r0["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)

            rec_a = self._make_receipt(op_h100_a, receipt_id="rec-a", speedup=1.25)
            self.assertEqual(rec_a["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)

            # 1 operator -> provisional
            r1 = evaluate_replication_status([rec_a], reg, now_utc=_NOW)
            self.assertEqual(r1["status"], "provisional")
            self.assertFalse(r1["work_record_awarded"])
            self.assertEqual(r1["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)

            # Mismatched GPU model (H100 + A100) must NOT count as replication!
            rec_a100 = self._make_receipt(
                op_a100_c,
                receipt_id="rec-a100",
                speedup=1.25,
                device_class="A100-SXM4-80GB",
                arch="sm_80",
            )
            r_mismatch = evaluate_replication_status([rec_a, rec_a100], reg, now_utc=_NOW)
            self.assertEqual(r_mismatch["status"], "provisional")
            self.assertEqual(r_mismatch["distinct_operators"], 1)
            self.assertEqual(len(r_mismatch["non_matching_hardware_receipts"]), 1)

            # 2 matching independent H100 operators agreeing -> reproduced!
            rec_b_ok = self._make_receipt(op_h100_b, receipt_id="rec-b-ok", speedup=1.23)
            r_repro = evaluate_replication_status([rec_a, rec_b_ok], reg, now_utc=_NOW)
            self.assertEqual(r_repro["status"], "reproduced")
            self.assertEqual(r_repro["distinct_operators"], 2)
            self.assertFalse(r_repro["work_record_awarded"])

            # 2 matching operators disagreeing -> disputed_quarantined (never pick faster!)
            rec_b_disagree = self._make_receipt(op_h100_b, receipt_id="rec-b-bad", speedup=1.80)
            r_dispute = evaluate_replication_status([rec_a, rec_b_disagree], reg, now_utc=_NOW)
            self.assertEqual(r_dispute["status"], "disputed_quarantined")
            self.assertTrue(r_dispute["quarantined"])
            self.assertIsNone(r_dispute["median_speedup"])
            self.assertIsNone(r_dispute["auto_selected_winner"])

            # Correctness / gradient mismatch -> disputed_quarantined
            rec_b_badgrad = self._make_receipt(
                op_h100_b, receipt_id="rec-b-grad", speedup=1.24, gradients_passed=False
            )
            r_grad = evaluate_replication_status([rec_a, rec_b_badgrad], reg, now_utc=_NOW)
            self.assertEqual(r_grad["status"], "disputed_quarantined")
            self.assertTrue(r_grad["quarantined"])

            # Device leaderboard separates H100 vs A100 and BF16 vs FP32, preserves slower proved reductions.
            rec_fp32 = self._make_receipt(op_h100_a, receipt_id="rec-fp32", speedup=1.10, precision="fp32")
            rec_slower_proved = self._make_receipt(
                op_h100_a,
                receipt_id="rec-slow-proved",
                speedup=0.88,
                candidate_sha=self._CAND_SLOW_SHA,
                proof_verified_reduction=True,
                work_cost_baseline=147_456,
                work_cost_candidate=143_360,
            )
            board = build_device_leaderboard(
                [rec_a, rec_b_ok, rec_a100, rec_fp32, rec_slower_proved],
                reg,
                now_utc=_NOW,
            )
            self.assertFalse(board["records_from_gpu_timing_allowed"])
            self.assertEqual(board["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)
            self.assertEqual(len(board["boards"]), 3)  # H100|bf16, H100|fp32, A100|bf16
            h100_bf16 = board["boards"][f"H100-SXM5-80GB|bf16|{self._SPEC_SHA[:12]}"]
            self.assertEqual(len(h100_bf16["entries"]), 2)
            self.assertTrue(h100_bf16["entries"][1]["regression"])
            self.assertTrue(h100_bf16["entries"][1]["proof_verified_reduction"])
            self.assertFalse(h100_bf16["entries"][0]["work_record_awarded_by_timing"])

            # Local emergency stop halts receipt verification cleanly.
            stop = LocalEmergencyStop(tmp / "LOCAL_STOP")
            stop.trigger("thermal_check")
            with self.assertRaises(FederationStopError):
                verify_federated_receipt(rec_a, reg, emergency_stop=stop, now_utc=_NOW)
            with self.assertRaises(FederationStopError):
                reg.check_local_policy_accepts_job("alice-h100:101", "A01", 60, emergency_stop=stop)

            # Key and operator revocation rejects future receipts and records audit trail.
            reg.revoke_key("bob-h100:102", "bob-h100:mldsa65-1", _NOW, reason="scheduled rotation")
            with self.assertRaises(FederationError):
                verify_federated_receipt(rec_b_ok, reg, now_utc=_NOW)
            r_after_revoke = evaluate_replication_status([rec_a, rec_b_ok], reg, now_utc=_NOW)
            self.assertEqual(r_after_revoke["status"], "provisional")
            self.assertEqual(len(r_after_revoke["rejected_receipts"]), 1)

            reg.revoke_operator("alice-h100:101", _NOW, reason="host retired")
            with self.assertRaises(FederationError):
                verify_federated_receipt(rec_a, reg, now_utc=_NOW)
            self.assertEqual(len(reg.revocation_audit), 2)

            # Schema rejects self-hosted runner attachment.
            bad_runner = copy.deepcopy(op_a100_c["record"])  # type: ignore[arg-type]
            bad_runner["operator_id"] = {"github_login": "bad-ci", "github_user_id": 2001}
            bad_runner["public_keys"][0]["key_id"] = "bad-ci:ed25519-1"
            bad_runner["public_keys"][1]["key_id"] = "bad-ci:mldsa65-1"
            bad_runner["isolation_attestation_summary"]["self_hosted_github_runner"] = True
            with self.assertRaises(FederationError):
                reg.register(bad_runner)


if __name__ == "__main__":
    unittest.main()
