# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for the Race to Zero problem registry, schemas, specs, and tutorial scorers."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.registry import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    DEFAULT_SPECS_DIR,
    MAX_PLAN_BYTES,
    MAX_PLAN_DEPTH,
    ValidationError,
    load_json_strict,
    load_registry,
    score_demo_causal,
    score_demo_spmv,
    score_demo_ternary,
    score_plan,
    validate_against_schema,
    validate_all_schemas,
    validate_all_specs,
    validate_plan_envelope,
    validate_registry,
    validate_schema_document,
)

HANDOFF_PROBLEMS_PATH = Path("/data/RaceToZero/Race-to-Zero-Problems.json")


class TestRegistryIntegrity(unittest.TestCase):
    @unittest.skipUnless(
        HANDOFF_PROBLEMS_PATH.is_file(),
        "External handoff file not present in clean checkout",
    )
    def test_verbatim_match_with_handoff_registry(self) -> None:
        self.assertEqual(
            DEFAULT_PROBLEMS_PATH.read_bytes(),
            HANDOFF_PROBLEMS_PATH.read_bytes(),
            "challenges/registry/problems.json must match upstream handoff byte-for-byte",
        )

    def test_exact_counts_and_draft_invariants(self) -> None:
        reg = load_registry()
        summary = validate_registry(reg)
        self.assertEqual(summary["schema_version"], "rtz-proposals-v2")
        counts = summary["counts"]
        self.assertEqual(counts["families"], 144)
        self.assertEqual(counts["collections"], 20)
        self.assertEqual(counts["machine_learning"], 100)
        self.assertEqual(counts["general_computing"], 44)
        self.assertEqual(counts["cases"], 433)
        self.assertEqual(counts["tutorials"], 3)
        self.assertEqual(counts["open_races"], 0)
        self.assertEqual(counts["dispatched_races"], 0)

        for fam in reg["families"]:
            self.assertEqual(fam["publication"], "draft")
            self.assertIs(fam["record_enabled"], False)
            self.assertIs(fam["dispatch_enabled"], False)

        # Verify documented upstream registry observations
        obs = summary["observations"]
        self.assertEqual(obs["launch_benchmark_families"], ["A01", "M01", "M02"])
        self.assertEqual(obs["null_work_unit_families"], ["E08", "M01"])
        self.assertEqual(obs["collections_spanning_multiple_domains"], ["Sequences and routing"])
        self.assertEqual(obs["families_without_3_cases"], {"A01": 6, "M01": 2, "M02": 2})
        self.assertTrue(obs["demo_ternary_negative_is_prose"])

    def test_open_race_flag_rejected(self) -> None:
        reg = load_registry()
        mutated = json.loads(json.dumps(reg))
        mutated["families"][0]["record_enabled"] = True
        with self.assertRaises(ValidationError):
            validate_registry(mutated)

    def test_score_plan_rejects_draft_and_unknown_ids(self) -> None:
        for bad_id in ("A01", "M01", "M02", "UNKNOWN", ""):
            with self.assertRaises(ValidationError):
                score_plan(bad_id, {})


class TestTutorialScorers(unittest.TestCase):
    def setUp(self) -> None:
        self.reg = load_registry()
        self.tutorials = {t["id"]: t for t in self.reg["tutorials"]}

    def test_demo_spmv_baseline_example_and_trace(self) -> None:
        base = score_demo_spmv([0, 1, 2, 3, 4, 5, 6, 7])
        self.assertEqual(base["cost"], 21)
        self.assertEqual(sum(base["per_row_misses"]), 21)
        self.assertEqual(len(base["per_row_misses"]), 8)
        self.assertEqual(len(base["trace"]), 24)

        ex = score_demo_spmv([0, 2, 6, 3, 4, 7, 1, 5])
        self.assertEqual(ex["cost"], 12)
        self.assertEqual(sum(ex["per_row_misses"]), 12)
        self.assertEqual(len(ex["trace"]), 24)

        # Envelope dict form also accepted
        ex_dict = score_demo_spmv({"order": [0, 2, 6, 3, 4, 7, 1, 5]})
        self.assertEqual(ex_dict["cost"], 12)

    def test_demo_spmv_exhaustive_40320_enumeration(self) -> None:
        cols = self.tutorials["demo-spmv"]["block_columns_by_row"]
        best_cost = 999
        first_min_trial = -1
        tied_min_count = 0
        steps: list[tuple[int, int]] = []
        for trial, perm in enumerate(itertools.permutations(range(8)), start=1):
            cost = score_demo_spmv(list(perm), block_columns_by_row=cols)["cost"]
            if cost < best_cost:
                best_cost = cost
                first_min_trial = trial
                tied_min_count = 1
                steps.append((trial, cost))
            elif cost == best_cost:
                tied_min_count += 1
        self.assertEqual(best_cost, 12)
        self.assertEqual(first_min_trial, 1235)
        self.assertEqual(tied_min_count, 17)
        self.assertEqual(
            steps,
            [
                (1, 21),
                (3, 20),
                (5, 18),
                (61, 17),
                (74, 16),
                (472, 15),
                (781, 14),
                (1235, 12),
            ],
        )

    def test_demo_spmv_rejections(self) -> None:
        bad_cases = [
            [0, 1, 2, 3, 4, 5, 6, 6],  # duplicate 6, missing 7
            [0, 1, 2, 3, 4, 5, 6],  # wrong length
            [0, 1, 2, 3, 4, 5, 6, 8],  # out of bounds
            [-1, 0, 1, 2, 3, 4, 5, 6],  # negative
            [True, 1, 2, 3, 4, 5, 6, 7],  # bool rejected
            {"order": [0, 1, 2, 3, 4, 5, 6, 7], "extra": 1},  # unknown key
        ]
        for bad in bad_cases:
            with self.subTest(bad=bad):
                with self.assertRaises(ValidationError):
                    score_demo_spmv(bad)

    def test_demo_causal_baseline_and_example(self) -> None:
        base = score_demo_causal([64] * 8)
        self.assertEqual(base["cost"], 147456)
        self.assertEqual(len(base["bands"]), 8)
        self.assertEqual(base["bands"][-1]["end_row"], 512)

        ex = score_demo_causal([64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32])
        self.assertEqual(ex["cost"], 143360)
        self.assertEqual(len(ex["bands"]), 12)
        self.assertEqual(sum(b["slots"] for b in ex["bands"]), 143360)

        ex_dict = score_demo_causal(
            {"heights": [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32]}
        )
        self.assertEqual(ex_dict["cost"], 143360)

    def test_demo_causal_rejections(self) -> None:
        with self.assertRaises(ValidationError) as ctx:
            score_demo_causal([64] * 7)
        self.assertIn("Missing 64 rows", str(ctx.exception))

        bad_cases = [
            [],  # empty
            [64] * 9,  # exceeds 512
            [32] * 13,  # > 12 bands
            [64] * 7 + [48, 16],  # disallowed height 48
            [64] * 7 + [32, 32.0],  # float rejected
            [True] + [64] * 8,  # bool rejected
            {"heights": [64] * 8, "extra": 1},  # extra key
        ]
        for bad in bad_cases:
            with self.subTest(bad=bad):
                with self.assertRaises(ValidationError):
                    score_demo_causal(bad)

    def test_demo_ternary_baseline_and_example(self) -> None:
        tut = self.tutorials["demo-ternary"]
        base = score_demo_ternary(tut["baseline"])
        self.assertEqual(base["cost"], 80)
        self.assertEqual(base["rows_verified"], 16)

        ex = score_demo_ternary(tut["example"])
        self.assertEqual(ex["cost"], 48)
        self.assertEqual(ex["rows_verified"], 16)

    def test_demo_ternary_rejections(self) -> None:
        tut = self.tutorials["demo-ternary"]
        ex = tut["example"]

        # output[0] = 0
        bad_out = {"ops": [list(op) for op in ex["ops"]], "out": [0] + list(ex["out"][1:])}
        with self.assertRaises(ValidationError):
            score_demo_ternary(bad_out)

        # self-reference / cycle (op 0 tries to read reg 32)
        cyclic = {"ops": [["add", 32, 0]], "out": list(range(16))}
        with self.assertRaises(ValidationError):
            score_demo_ternary(cyclic)

        # future reference (op 0 tries to read reg 33)
        future = {"ops": [["add", 0, 33]], "out": list(range(16))}
        with self.assertRaises(ValidationError):
            score_demo_ternary(future)

        # > 96 ops
        too_many = {"ops": [["add", 0, 0]] * 97, "out": list(range(16))}
        with self.assertRaises(ValidationError):
            score_demo_ternary(too_many)

        # extra key / missing key / bad op / bool index / short out
        other_bad = [
            {"ops": ex["ops"], "out": ex["out"], "extra": 1},
            {"ops": ex["ops"]},
            {"ops": [["mul", 0, 1]], "out": list(range(16))},
            {"ops": [["add", True, 1]], "out": list(range(16))},
            {"ops": ex["ops"], "out": ex["out"][:-1]},
        ]
        for bad in other_bad:
            with self.subTest(bad_keys=list(bad.keys()) if isinstance(bad, dict) else bad):
                with self.assertRaises(ValidationError):
                    score_demo_ternary(bad)


class TestStrictJsonLoader(unittest.TestCase):
    def test_duplicate_keys_rejected(self) -> None:
        with self.assertRaises(ValidationError) as ctx:
            load_json_strict(b'{"a": 1, "a": 2}')
        self.assertIn("Duplicate", str(ctx.exception))

        with self.assertRaises(ValidationError):
            load_json_strict(b'{"outer": {"x": 1, "y": 2, "x": 3}}')

    def test_deep_nesting_rejected_without_recursion_error(self) -> None:
        moderate = ("[" * 20 + "]" * 20).encode("utf-8")
        with self.assertRaises(ValidationError) as ctx:
            load_json_strict(moderate, max_depth=12)
        self.assertIn("depth", str(ctx.exception).lower())

        extreme = ("[" * 5000 + "]" * 5000).encode("utf-8")
        with self.assertRaises(ValidationError) as ctx2:
            load_json_strict(extreme, max_depth=MAX_PLAN_DEPTH)
        self.assertIn("depth", str(ctx2.exception).lower())

        # Escaped brackets inside strings must NOT count as nesting depth
        quoted = b'{"note": "[[[[[[[[[[[[[[[[[[[[]]]]]]]]]]]]]]]]]]]]"}'
        parsed = load_json_strict(quoted, max_depth=2)
        self.assertIn("note", parsed)

    def test_byte_limit_non_finite_bom_and_bad_utf8_rejected(self) -> None:
        oversized = b'{"a": "' + b"x" * MAX_PLAN_BYTES + b'"}'
        with self.assertRaises(ValidationError):
            load_json_strict(oversized, max_bytes=MAX_PLAN_BYTES)

        for bad in (b'{"x": NaN}', b'{"x": Infinity}', b'{"x": -Infinity}', b'\xef\xbb\xbf{}', b"\xff\xfe"):
            with self.subTest(bad=bad):
                with self.assertRaises(ValidationError):
                    load_json_strict(bad)


class TestSchemasAndSpecs(unittest.TestCase):
    EXPECTED_SCHEMAS = {
        "plan-envelope.schema.json",
        "demo-spmv.schema.json",
        "demo-causal.schema.json",
        "demo-ternary.schema.json",
        "a01-sdpa-plan.schema.json",
        "m01-gemv-plan.schema.json",
        "m02-gemm-plan.schema.json",
        "race-manifest.schema.json",
        "race-contracts.schema.json",
        "event-record.schema.json",
        "gpu-job-manifest.schema.json",
        "snapshot.schema.json",
        "agent-instruction-manifest.schema.json",
        "activation-matrix.schema.json",
        "approval-policy.schema.json",
        "artifact-evidence.schema.json",
        "autonomy-config.schema.json",
        "capabilities.schema.json",
        "challenge-coverage.schema.json",
        "challenge-package.schema.json",
        "classical-backlog.schema.json",
        "community-discussions.schema.json",
        "community-handoff.schema.json",
        "continuity-manifest.schema.json",
        "coverage-audit.schema.json",
        "dist-manifest.schema.json",
        "family-aliases.schema.json",
        "federated-operator.schema.json",
        "licence-provenance.schema.json",
        "obean-optimiser.schema.json",
        "offline-dependency-manifest.schema.json",
        "optimiser-benchmark.schema.json",
        "proposal-map.schema.json",
        "release-decision.schema.json",
        "reviewer-registry.schema.json",
        "task-index.schema.json",
        "test-evidence.schema.json",
        "verification-bundle.schema.json",
        "worker-policy.schema.json",
    }

    def test_all_schemas_valid_draft_2020_12(self) -> None:
        found = set(validate_all_schemas(DEFAULT_SCHEMAS_DIR))
        self.assertEqual(found, self.EXPECTED_SCHEMAS)
        for name in sorted(found):
            doc = load_json_strict(DEFAULT_SCHEMAS_DIR / name)
            validate_schema_document(doc, label=name)
            self.assertEqual(doc["$schema"], "https://json-schema.org/draft/2020-12/schema")
            self.assertTrue(doc["$id"].startswith("https://race-to-zero.github.io/schemas/"))
            self.assertEqual(doc["type"], "object")

    def test_external_ref_rejected(self) -> None:
        bad_schema = {
            "$schema": "https://json-schema.org/draft/2020-12/schema",
            "$id": "https://example.invalid/bad.schema.json",
            "type": "object",
            "$ref": "https://evil.invalid/remote.json",
        }
        with self.assertRaises(ValidationError):
            validate_against_schema({}, bad_schema)

    def test_plan_envelope_validation_end_to_end(self) -> None:
        res = validate_plan_envelope(
            {
                "race_id": "demo-causal",
                "spec_version": 1,
                "parent_id": None,
                "plan": {
                    "heights": [64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32]
                },
            }
        )
        self.assertTrue(res["schema_valid"])
        self.assertEqual(res["score"]["cost"], 143360)

        # Extra top-level field (e.g. contributor credit) must be rejected
        with self.assertRaises(ValidationError):
            validate_plan_envelope(
                {
                    "race_id": "demo-spmv",
                    "spec_version": 1,
                    "parent_id": None,
                    "credit": "@spoof",
                    "plan": {"order": [0, 2, 6, 3, 4, 7, 1, 5]},
                }
            )

        # Bool masquerading as integer must be rejected by schema
        with self.assertRaises(ValidationError):
            validate_plan_envelope(
                {
                    "race_id": "demo-spmv",
                    "spec_version": 1,
                    "parent_id": None,
                    "plan": {"order": [False, 1, 2, 3, 4, 5, 6, 7]},
                }
            )

        # Draft race rejected fail-closed
        with self.assertRaises(ValidationError):
            validate_plan_envelope(
                {
                    "race_id": "A01",
                    "spec_version": 1,
                    "parent_id": None,
                    "plan": {"case_id": "A01-1"},
                }
            )

    def test_all_specs_valid_and_drafts_closed(self) -> None:
        res = validate_all_specs(DEFAULT_SPECS_DIR)
        self.assertEqual(
            set(res["tutorials"]),
            {"demo-spmv.json", "demo-causal.json", "demo-ternary.json"},
        )
        self.assertEqual(
            set(res["drafts"]),
            {"A01.json", "M01.json", "M02.json", "M03.json", "N03.json", "A03.json", "O02.json"},
        )
        for name in res["drafts"]:
            doc = load_json_strict(DEFAULT_SPECS_DIR / "drafts" / name)
            self.assertEqual(doc["status"], "draft")
            self.assertIs(doc["record_enabled"], False)
            self.assertIs(doc["dispatch_enabled"], False)
            self.assertGreater(len(doc["blockers"]), 0)

        m01 = load_json_strict(DEFAULT_SPECS_DIR / "drafts" / "M01.json")
        self.assertIsNone(m01["proposed_work_unit"])
        self.assertIs(m01["timing_only"], True)

    def test_exported_snapshots_match_snapshot_schema(self) -> None:
        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        public_path = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
        dev_path = REPO_ROOT / "snapshots" / "dev-fixtures" / "snapshot.json"
        self.assertTrue(public_path.is_file(), "snapshots/public/snapshot.json missing")
        self.assertTrue(dev_path.is_file(), "snapshots/dev-fixtures/snapshot.json missing")

        public_snap = load_json_strict(public_path, max_bytes=8_388_608)
        validate_against_schema(public_snap, schema)
        self.assertEqual(public_snap["fixture_mode"], "production")
        self.assertEqual(public_snap["counts"]["open_races"], 379)
        self.assertEqual(public_snap["counts"]["primary_open_families"], 128)
        self.assertEqual(public_snap["counts"]["classical_open_families"], 10)
        self.assertEqual(public_snap["counts"]["ml_frontier_open_count"], 241)
        self.assertEqual(public_snap["counts"]["ml_frontier_total_families"], 269)
        self.assertEqual(public_snap["counts"]["ml_frontier_roadmap_families"], 100)
        self.assertEqual(public_snap["counts"]["ml_frontier_gen2_families"], 169)
        self.assertEqual(public_snap["counts"]["draft_families"], 9)
        self.assertEqual(public_snap["counts"]["primary_draft_families"], 9)
        self.assertEqual(public_snap["counts"]["classical_draft_proposals"], 34)
        self.assertEqual(public_snap["counts"]["open_competitive_cases"], 1130)
        self.assertEqual(public_snap["counts"]["assignable_cases"], 1128)
        self.assertEqual(public_snap["counts"]["formally_optimal_cases"], 44)
        self.assertEqual(public_snap["counts"]["solved_challenges"], 32)
        if not public_snap["entries"]:
            self.assertIsNone(public_snap["last_scientific_record_utc"])
        else:
            self.assertIsInstance(public_snap["last_scientific_record_utc"], str)

        dev_snap = load_json_strict(dev_path, max_bytes=4_194_304)
        validate_against_schema(dev_snap, schema)
        self.assertEqual(dev_snap["fixture_mode"], "development_only")
        self.assertGreater(len(dev_snap["entries"]), 0)
        self.assertGreater(len(dev_snap["gpu_timings"]), 0)
        for entry in dev_snap["entries"]:
            self.assertNotEqual(entry["status"], "pending_gpu")
            self.assertIn(entry["formal_status"], {"verified", "suspended", "withdrawn", "failed_check"})
            self.assertIn(entry["performance_evidence"], {"T0", "T1", "T2", "T3"})
            self.assertEqual(entry["gpu_benchmarking"], "disabled_by_policy")
        bad_pending = json.loads(json.dumps(dev_snap))
        bad_pending["entries"][0]["status"] = "pending_gpu"
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_pending, schema)

        # Reject legacy boolean fixture_mode and wrong counts keys
        bad_mode = dict(public_snap, fixture_mode=False)
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_mode, schema)

        bad_counts = dict(public_snap, counts={"families": 144})
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_counts, schema)

    def test_transparency_fields_in_snapshot_and_event_schemas(self) -> None:
        snap_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        dev_snap = load_json_strict(REPO_ROOT / "snapshots" / "dev-fixtures" / "snapshot.json", max_bytes=4_194_304)
        digest_a = "a" * 64
        digest_b = "b" * 64
        digest_c = "c" * 64

        with_tlog = json.loads(json.dumps(dev_snap))
        with_tlog["transparency"] = {
            "algorithm": "sha256",
            "merkle_scheme": "rfc6962",
            "tree_size": 7,
            "merkle_root_sha256": digest_a,
            "head_event_sha256": digest_b,
            "checkpoint_format": "c2sp-tlog-checkpoint-v1",
            "checkpoint_url": "/transparency/checkpoint.txt",
            "keyring_url": "/transparency/keyring.json",
            "attestation_verify_cmd": "gh attestation verify snapshot.json",
            "reconstruct_cmd": "python3 -m tools.transparency verify",
            "benchmark_disclaimer": "Hashes prove integrity, not hardware speed.",
            "signature_status": "unsigned_local_dev",
        }
        with_tlog["entries"][0].update(
            {
                "discovery_id": "RTZ-000001",
                "content_sha256": digest_a,
                "parent_content_sha256": None,
                "spec_sha256": digest_b,
                "source_kind": "sbean_bean",
                "source_sha256": digest_c,
                "merkle_leaf_index": 0,
                "signature_key_id": "key-dev-1",
                "attestation_url": "https://example.invalid/attestation",
                "prev_event_sha256": None,
                "event_sha256": digest_b,
            }
        )
        validate_against_schema(with_tlog, snap_schema)

        bad_tlog = json.loads(json.dumps(with_tlog))
        bad_tlog["transparency"]["merkle_scheme"] = "sha1"
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_tlog, snap_schema)

        bad_entry = json.loads(json.dumps(with_tlog))
        bad_entry["entries"][0]["discovery_id"] = "RTZ-123"
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_entry, snap_schema)

        bad_kind = json.loads(json.dumps(with_tlog))
        bad_kind["entries"][0]["source_kind"] = "python_script"
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_kind, snap_schema)

        event_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "event-record.schema.json")
        base_event = {
            "schema_version": "rtz-event-v1",
            "event_id": "ev-0001",
            "event_type": "accepted_record",
            "timestamp_utc": "2026-12-28T14:00:00Z",
            "race_id": "A01",
            "spec_version": 1,
            "entry_id": "ent-0001",
            "parent_entry_id": None,
            "supersedes_event_id": None,
            "issue_number": 1,
            "issue_url": "https://github.com/race-to-zero/race-to-zero.github.io/issues/1",
            "source_revision": "0" * 40,
            "owner_github_id": 12345,
            "owner_handle": "alice",
            "agent_id": "agt_12345_s1",
            "agent_alias": "WREN",
            "decision": "accepted",
            "work_cost": 143360,
            "work_unit": "forward score slots",
            "timing_id": None,
            "operator_status": "gpu_pending",
            "proof_receipt_sha256": digest_a,
            "reason": "Proved step",
            "signature_ref": None,
        }
        validate_against_schema(base_event, event_schema)

        chained_event = dict(
            base_event,
            seq=0,
            prev_event_sha256=None,
            event_sha256=digest_b,
            discovery_id="RTZ-000001",
            content_sha256=digest_c,
        )
        validate_against_schema(chained_event, event_schema)

        for bad_patch in (
            {"seq": -1},
            {"prev_event_sha256": "not-hex"},
            {"event_sha256": None},
            {"discovery_id": "RTZ-42"},
            {"content_sha256": "abc"},
        ):
            with self.subTest(bad_patch=bad_patch):
                with self.assertRaises(ValidationError):
                    validate_against_schema(dict(chained_event, **bad_patch), event_schema)

    def test_optional_agents_dashboard_in_snapshot_schema(self) -> None:
        snap_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        public_snap = load_json_strict(REPO_ROOT / "snapshots" / "public" / "snapshot.json", max_bytes=8_388_608)

        with_agents = json.loads(json.dumps(public_snap))
        with_agents["agents"] = {
            "active_count": 0,
            "registered_slots": 0,
            "max_active_per_owner": 30,
            "lease_window_minutes": 15,
            "checkin_interval_minutes": 5,
            "active_sessions": [],
            "roster": [],
        }
        validate_against_schema(with_agents, snap_schema)

        with_session = json.loads(json.dumps(with_agents))
        with_session["agents"]["active_count"] = 1
        with_session["agents"]["registered_slots"] = 1
        with_session["agents"]["active_sessions"] = [
            {
                "agent_id": "agt_900001_s1",
                "agent_name": "ROBIN",
                "owner_handle": "demo-alice",
                "slot": 1,
                "race_id": "A01",
                "spec_version": 1,
                "status": "verifying",
                "last_action": "Checking plan",
                "last_checkin_utc": "2026-12-28T14:15:00Z",
                "discovery_id": "RTZ-000001",
            }
        ]
        with_session["agents"]["roster"] = [
            {
                "agent_id": "agt_900001_s1",
                "agent_name": "ROBIN",
                "owner_handle": "demo-alice",
                "slot": 1,
                "status": "active",
                "active_tasks": 1,
            }
        ]
        validate_against_schema(with_session, snap_schema)

        bad_status = json.loads(json.dumps(with_session))
        bad_status["agents"]["active_sessions"][0]["status"] = "online"
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_status, snap_schema)

        bad_limit = json.loads(json.dumps(with_agents))
        bad_limit["agents"]["max_active_per_owner"] = 0
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_limit, snap_schema)

    def test_snapshot_optional_contract_and_verification_dimensions(self) -> None:
        snap_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "snapshot.schema.json")
        dev_snap = load_json_strict(REPO_ROOT / "snapshots" / "dev-fixtures" / "snapshot.json", max_bytes=4_194_304)
        extended = json.loads(json.dumps(dev_snap))
        extended["families"][0]["contract"] = {
            "activation_status": "draft",
            "requires_backward": True,
            "semantic_verifier_status": "tile_plan_only",
        }
        extended["entries"][0]["verification_dimensions"] = {
            "format_and_syntax": "pass",
            "gradient_correctness": "unverified",
            "empirical_performance": None,
        }
        validate_against_schema(extended, snap_schema)

    def test_wave1_canonical_release_schemas_positive_and_negative(self) -> None:
        h40_a = "a" * 40
        h40_b = "b" * 40
        h64_a = "a" * 64
        h64_b = "b" * 64
        h64_c = "c" * 64
        h64_d = "d" * 64

        # 1. dist-manifest.schema.json
        dist_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "dist-manifest.schema.json")
        valid_dist = {
            "schema_version": "rtz-dist-manifest-v1",
            "files": [
                {"path": "index.html", "sha256": h64_a, "bytes": 1024},
                {"path": "assets/a..b.js", "sha256": h64_b, "bytes": 0},
            ],
        }
        validate_against_schema(valid_dist, dist_schema)
        for bad_path in ("/index.html", "../secret", "dir/../index.html", "a\\b.js", "a//b.js", ""):
            with self.subTest(bad_path=bad_path):
                with self.assertRaises(ValidationError):
                    validate_against_schema(
                        {"schema_version": "rtz-dist-manifest-v1", "files": [{"path": bad_path, "sha256": h64_a, "bytes": 1}]},
                        dist_schema,
                    )
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_dist, snapshot_sha256=h64_c), dist_schema)

        # 2. artifact-evidence.schema.json
        art_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "artifact-evidence.schema.json")
        valid_art = {
            "schema_version": "rtz-artifact-evidence-v1",
            "eng_repo_commit_sha": h40_a,
            "site_repo_commit_sha": h40_b,
            "snapshot_sha256": h64_a,
            "dist_manifest_sha256": h64_b,
            "artifact_tar_sha256": h64_c,
            "candidate_run_id": 42,
            "candidate_workflow": ".github/workflows/release-candidate.yml",
            "candidate_repository": "race-to-zero/race-to-zero.github.io",
            "deterministic_tar": True,
            "created_utc": "2026-12-28T16:00:00Z",
            "cross_repo_provenance": {
                "eng_repo": "race-to-zero/race-to-zero-engine",
                "eng_repo_commit_sha": h40_a,
                "snapshot_manifest_sha256": h64_a,
                "expansion_catalogue_sha256": h64_b,
                "contracts_sha256": h64_c,
                "reviewer_registry_sha256": h64_d,
            },
            "attestations": [
                {
                    "subject_name": subj,
                    "subject_digest_sha256": dig,
                    "bundle_sha256": h64_d,
                    "predicate_type": "https://slsa.dev/provenance/v1",
                    "workflow_ref": "race-to-zero/race-to-zero.github.io/.github/workflows/release-candidate.yml@refs/heads/main",
                    "commit_sha": h40_b,
                    "run_id": 42,
                    "verified_by": "gh attestation verify",
                }
                for subj, dig in (
                    ("artifact.tar", h64_c),
                    ("dist-manifest.json", h64_b),
                    ("snapshot.json", h64_a),
                )
            ],
        }
        validate_against_schema(valid_art, art_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_art, attested=True), art_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_art, attestations=valid_art["attestations"][:2]), art_schema)
        missing_prov = dict(valid_art)
        missing_prov.pop("cross_repo_provenance")
        with self.assertRaises(ValidationError):
            validate_against_schema(missing_prov, art_schema)

        # 3. test-evidence.schema.json
        test_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "test-evidence.schema.json")
        valid_test_ev = {
            "schema_version": "rtz-test-evidence-v1",
            "eng_repo_commit_sha": h40_a,
            "site_repo_commit_sha": h40_b,
            "snapshot_sha256": h64_a,
            "generated_utc": "2026-12-28T16:00:00Z",
            "expires_utc": "2027-01-04T16:00:00Z",
            "ai_security_review_status": "conditional_stage_0",
            "findings": [{"id": "M-07", "severity": "medium", "resolved": True}],
            "autonomous_production_promotion_allowed": False,
            "checks": {"registry_validator_pass": True, "sbom_check_pass": True},
        }
        validate_against_schema(valid_test_ev, test_schema)
        for forbidden_check in (
            "artifact_digest_bound_and_attested",
            "independent_human_security_approval",
            "founder_launch_approval",
        ):
            with self.subTest(forbidden_check=forbidden_check):
                bad_ev = json.loads(json.dumps(valid_test_ev))
                bad_ev["checks"][forbidden_check] = True
                with self.assertRaises(ValidationError):
                    validate_against_schema(bad_ev, test_schema)

        # 4. release-decision.schema.json (detached + 2 reviewers + registry/policy bindings)
        rel_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "release-decision.schema.json")
        valid_rel = {
            "schema_version": "rtz-release-decision-v1",
            "detached": True,
            "stage": "stage_0_static_website",
            "eng_repo_commit_sha": h40_a,
            "site_repo_commit_sha": h40_b,
            "candidate_run_id": 42,
            "snapshot_sha256": h64_a,
            "artifact_tar_sha256": h64_c,
            "dist_manifest_sha256": h64_b,
            "artifact_evidence_sha256": h64_d,
            "reviewer_registry_sha256": h64_d,
            "policy_mode": "bootstrap_founder_plus_security",
            "intake_status": "paused",
            "release_pr_repo": "race-to-zero/race-to-zero.github.io",
            "release_pr_number": 7,
            "authorized_human_reviewers": [
                {"github_login": "rev-a", "github_user_id": 101, "org_id": "org-a"},
                {"github_login": "rev-b", "github_user_id": 202, "org_id": "org-b"},
            ],
            "test_evidence_sha256": h64_d,
            "created_utc": "2026-12-28T16:05:00Z",
            "expires_utc": "2027-01-04T16:05:00Z",
            "notes": "Detached post-build release decision.",
        }
        validate_against_schema(valid_rel, rel_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_rel, detached=False), rel_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_rel, authorized_human_reviewers=valid_rel["authorized_human_reviewers"][:1]), rel_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_rel, intake_status="closed"), rel_schema)
        with self.assertRaises(ValidationError):
            validate_against_schema(dict(valid_rel, policy_mode="self_approved"), rel_schema)

        # 5. reviewer-registry.schema.json (independent trust root & policy locks)
        rev_schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "reviewer-registry.schema.json")
        live_rev = load_json_strict(REPO_ROOT / "security" / "reviewers.json")
        validate_against_schema(live_rev, rev_schema)
        for bad_flag in ("ai_or_bot_allowed", "self_approval_allowed", "allow_self_appointment"):
            with self.subTest(bad_policy_flag=bad_flag):
                mut = json.loads(json.dumps(live_rev))
                mut["governance_policy"][bad_flag] = True
                with self.assertRaises(ValidationError):
                    validate_against_schema(mut, rev_schema)
        bad_role = json.loads(json.dumps(live_rev))
        bad_role["reviewers"] = [
            {
                "github_login": "rev-a",
                "github_user_id": 101,
                "org_id": "org-a",
                "operator_id": "op-a",
                "roles": ["ai_agent"],
                "status": "active",
                "added_by_pr": 1,
                "appointed_by": None,
                "revoked_utc": None,
                "expires_utc": None,
            }
        ]
        with self.assertRaises(ValidationError):
            validate_against_schema(bad_role, rev_schema)

    def test_cli_validator_exit_code_and_summary(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.registry.validator"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        for expected_line in (
            "Families: 144",
            "Collections: 20",
            "Machine learning: 100",
            "General computing: 44",
            "Total cases: 433",
            "Tutorials: 3",
            "Open races (record_enabled): 0",
            "Dispatched races (dispatch_enabled): 0",
            "Schemas validated: 39",
            "Specs validated: 3 tutorials, 7 drafts",
            "VALIDATION: PASS",
        ):
            self.assertIn(expected_line, proc.stdout)

    def test_cli_fails_nonzero_on_corrupted_registry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad_path = Path(tmp) / "bad.json"
            bad_path.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "challenges.registry.validator",
                    "--registry",
                    str(bad_path),
                    "--registry-only",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("FAIL", proc.stderr)


class TestRaceContracts(unittest.TestCase):
    def test_generate_contracts_check_matches_byte_for_byte(self) -> None:
        from challenges.contracts import training_races_requiring_backward

        expected_n = len(training_races_requiring_backward())
        proc = subprocess.run(
            [sys.executable, "-m", "challenges.contracts.generate_contracts", "--check"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn(
            f"CONTRACTS CHECK PASS: 144 families, 3 tutorials, {expected_n} training_backward",
            proc.stdout,
        )

    def test_races_json_validates_against_schema_and_invariants(self) -> None:
        from challenges.contracts import (
            DEFAULT_CONTRACTS_PATH,
            DEFAULT_RESOURCE_LIMITS,
            VERIFICATION_DIMENSIONS,
            get_race_contract,
            load_race_contracts,
            training_races_requiring_backward,
        )
        expected_training_backward = frozenset({
            "A01", "A02", "A03", "B02", "B03", "B04", "B06", "C01", "C05", "C08",
            "D01", "D02", "D04", "D05", "D07", "D08", "E02", "E04", "E07", "F01",
            "F02", "F03", "F04", "F05", "M02", "M05", "P01", "P06", "P08", "Q07",
            "Q08", "R02", "R06", "S04", "V02", "V03",
        })

        schema = load_json_strict(DEFAULT_SCHEMAS_DIR / "race-contracts.schema.json")
        doc = load_json_strict(DEFAULT_CONTRACTS_PATH, max_bytes=2_097_152, max_depth=16)
        validate_against_schema(doc, schema)

        self.assertEqual(doc["schema_version"], "rtz-race-contracts-v1")
        self.assertEqual(doc["family_count"], 144)
        self.assertEqual(len(doc["races"]), 144)
        self.assertEqual(len(doc["tutorials"]), 3)
        self.assertEqual(doc["training_backward_count"], len(expected_training_backward))

        reg = load_registry()
        reg_ids = {f["id"] for f in reg["families"]}
        self.assertEqual(set(doc["races"].keys()), reg_ids)

        bwd_ids = training_races_requiring_backward()
        self.assertEqual(len(bwd_ids), doc["training_backward_count"])
        self.assertEqual(bwd_ids, expected_training_backward)
        self.assertIn("D05", bwd_ids)
        self.assertNotIn("K07", bwd_ids)
        self.assertFalse(get_race_contract("K07")["requires_backward"])
        self.assertIn("directional", get_race_contract("K07")["backward_rationale"].lower())

        for section in (doc["races"], doc["tutorials"]):
            for rid, contract in section.items():
                self.assertEqual(contract["race_id"], rid)
                vr = contract["verification_requirements"]
                self.assertEqual(tuple(vr["dimensions"]), VERIFICATION_DIMENSIONS)
                self.assertEqual(
                    set(contract["resource_limits"].keys()),
                    set(DEFAULT_RESOURCE_LIMITS.keys()),
                )
                self.assertTrue(all(v >= 1 for v in contract["resource_limits"].values()))

        for fid, contract in doc["races"].items():
            self.assertEqual(contract["activation_status"], "draft", f"{fid} must stay draft")
            if contract["requires_backward"]:
                self.assertGreater(len(contract["required_gradients"]), 0, fid)

        for tid, contract in doc["tutorials"].items():
            self.assertEqual(contract["activation_status"], "tutorial", tid)

        # Timing-only families
        for timing_id in ("M01", "E08"):
            c = get_race_contract(timing_id)
            self.assertTrue(c["cost_metric"]["timing_only"])
            self.assertIsNone(c["cost_metric"]["unit"])
            self.assertEqual(c["accepted_kinds"], ["cbean", "bean"])
            self.assertTrue(c["benchmark_requirements"]["timing_only"])

        # A01 honest tile_plan_only status
        a01 = get_race_contract("A01")
        self.assertTrue(a01["requires_backward"])
        self.assertEqual(a01["required_gradients"], ["dQ", "dK", "dV"])
        self.assertEqual(a01["verification_requirements"]["semantic_verifier_status"], "tile_plan_only")
        self.assertEqual(a01["verification_requirements"]["lean_checker_module"], "RaceToZero.A01Training")
        unproved_text = " ".join(a01["verification_requirements"]["unproved_obligations"]).lower()
        for term in ("softmax", "bf16", "dq", "dk", "dv"):
            self.assertIn(term, unproved_text)

        # M03 / N03 honest Lean checker mapping with tutorial-only caveat
        m03 = get_race_contract("M03")
        self.assertEqual(m03["verification_requirements"]["semantic_verifier_status"], "implemented")
        self.assertEqual(m03["verification_requirements"]["lean_checker_module"], "RaceToZero.M03")
        self.assertEqual(DEFAULT_RESOURCE_LIMITS["max_ast_nodes"], 2048)
        self.assertEqual(m03["resource_limits"]["max_ast_nodes"], 2048)
        self.assertGreaterEqual(m03["resource_limits"]["max_expanded_ops"], 8192)
        demo_t = get_race_contract("demo-ternary")
        self.assertEqual(demo_t["resource_limits"]["max_ast_nodes"], 2048)
        self.assertGreaterEqual(demo_t["resource_limits"]["max_expanded_ops"], 8192)
        n03 = get_race_contract("N03")
        self.assertEqual(n03["verification_requirements"]["semantic_verifier_status"], "implemented")
        self.assertEqual(n03["verification_requirements"]["lean_checker_module"], "RaceToZero.N03")

        # get_race_contract resolves tutorials and raises KeyError on unknown ID
        self.assertEqual(get_race_contract("demo-spmv")["activation_status"], "tutorial")
        self.assertEqual(load_race_contracts()["family_count"], 144)
        with self.assertRaises(KeyError):
            get_race_contract("DOES-NOT-EXIST")

    def test_continuity_block_rejects_forged_signature(self) -> None:
        from tools.export_snapshot import _build_continuity_block

        live_cm = load_json_strict(REPO_ROOT / "transparency" / "continuity_manifest.json")
        # Unsigned genesis succeeds cleanly with exact status
        unsigned_block = _build_continuity_block()
        self.assertEqual(unsigned_block["signature_status"], "unsigned_genesis")

        # Forged non-empty signature MUST raise ValueError (never emit "signed" or "unsigned_genesis")
        forged = json.loads(json.dumps(live_cm))
        forged["signatures"] = [
            {
                "algorithm": "ed25519",
                "key_id": "forged-key-1",
                "sig_b64": "AAAA",
            }
        ]
        with tempfile.TemporaryDirectory() as td:
            tmp_cm = Path(td) / "continuity_manifest.json"
            tmp_cm.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaises(ValueError):
                _build_continuity_block(continuity_manifest_path=tmp_cm)

    def test_snapshot_export_blocks_gm_open_race(self) -> None:
        from tools.export_snapshot import _enforce_publication_licence_gate

        reg = load_registry()
        # Closed production snapshot passes
        _enforce_publication_licence_gate(reg, [])
        # Opening a gm-citing family (M01) fails closed at publication boundary
        with self.assertRaises(ValidationError) as ctx:
            _enforce_publication_licence_gate(reg, [{"id": "M01"}])
        self.assertIn("gm", str(ctx.exception))
        self.assertIn("M01", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
