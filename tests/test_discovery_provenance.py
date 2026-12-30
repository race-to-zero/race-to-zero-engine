# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for orthogonal scientific provenance validation and classifications."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools import discovery_provenance as dp


def _make_valid_record(**overrides):
    rec = {
        "case_id": "ML099-1",
        "race_id": "ML099",
        "spec_version": 1,
        "investigation_group": "test_group",
        "classifications": ["VERIFIED_IMPROVEMENT"],
        "cost_model": {
            "contract_classification": "mathematical_subproblem",
            "metric_unit": "Exact operations",
            "executable_scope_note": "Synthetic test scope.",
            "semantic_verifier_status": "implemented",
            "require_backward": False,
            "causal_executability": "CAUSAL",
            "claims_causal_training_speedup": False,
        },
        "naive_baseline": {"cost": 100},
        "shipped_reference": {"cost": 80},
        "previous_incumbent": {"entry_id": "E-ML099-v1-PR1", "pr_number": 1, "cost": 70},
        "current_incumbent": {"cost": 60},
        "best_comparable_published_result": None,
        "formal_lower_bound": None,
        "remaining_gap": None,
        "primary_literature_references": [
            {
                "citation": "Example Author (2020), Example Title, Example Journal",
                "date": "2020",
                "verification_status": "verified_primary",
                "relevance": "Test reference.",
            }
        ],
        "generalization_evidence": {
            "status": "instance_specific",
            "larger_scale_tested": False,
            "notes": "Single instance only.",
        },
        "independent_replication_status": "single_operator_lean_replayed",
        "independent_review_signoff": False,
        "falsification_signoff": False,
        "hardware_evidence": {
            "measured_gpu_speedup": False,
            "hardware_speedup_claimed": False,
            "status": "unmeasured",
            "notes": "No GPU timing measured.",
        },
        "contributor_and_lineage": {
            "owner_handle": "tester",
            "owner_id": 12345,
            "current_pr_number": 2,
            "discovery_id": "RTZ-000002",
            "entry_id": "E-ML099-v1-PR2",
            "canonical_sbean_sha256": "a" * 64,
            "submission_path": "submissions/ML099/v1/test/candidate.sbean",
            "lineage_chain": ["PR#1:70", "PR#2:60"],
            "recorded_at": "2026-12-29T00:00:00Z",
            "theorem": "RaceToZero.Test.sound",
            "authorship_mode": "agent",
        },
        "novelty_verdict_note": "Beats shipped reference only; no novelty claim.",
    }
    rec.update(overrides)
    return rec


def _wrap_doc(records, include_summary=False):
    doc = {
        "schema_version": dp.SCHEMA_VERSION,
        "classification_taxonomy": list(dp.ALLOWED_CLASSIFICATIONS),
        "source_commits": {
            "open_algorithm_agents_origin_main": "1" * 40,
            "race_to_zero_engine_head": "2" * 40,
            "competition_data_ref": "3" * 40,
        },
        "records": records,
    }
    if include_summary:
        counts = {t: 0 for t in dp.ALLOWED_CLASSIFICATIONS}
        for r in records:
            for t in r["classifications"]:
                counts[t] += 1
        doc["summary_counts"] = {"total_records": len(records), "by_classification": counts}
    return doc


class DiscoveryProvenanceTests(unittest.TestCase):
    def test_valid_minimal_record(self):
        doc = _wrap_doc([_make_valid_record()], include_summary=True)
        summary = dp.validate_document(doc)
        self.assertEqual(summary["total_records"], 1)
        self.assertEqual(summary["by_classification"]["VERIFIED_IMPROVEMENT"], 1)
        self.assertEqual(summary["by_classification"]["PROVEN_OPTIMAL"], 0)

    def test_reject_duplicate_json_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "dup.json"
            p.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            with self.assertRaisesRegex(dp.ProvenanceValidationError, "Duplicate JSON key"):
                dp.load_classifications_strict(p)

    def test_reject_unknown_or_duplicate_or_empty_tags(self):
        for bad_tags in ([], ["MAGIC_NOVELTY"], ["VERIFIED_IMPROVEMENT", "VERIFIED_IMPROVEMENT"]):
            doc = _wrap_doc([_make_valid_record(classifications=bad_tags)])
            with self.assertRaises(dp.ProvenanceValidationError):
                dp.validate_document(doc)

    def test_reject_false_new_instance_record_from_shipped_ref(self):
        # Beating shipped_reference alone without a comparable published result must fail.
        rec = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "NEW_INSTANCE_RECORD"],
            best_comparable_published_result=None,
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "NEW_INSTANCE_RECORD"):
            dp.validate_document(_wrap_doc([rec]))

    def test_reject_new_instance_record_unverified_or_not_strictly_better(self):
        rec1 = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "NEW_INSTANCE_RECORD"],
            best_comparable_published_result={
                "value": 60,
                "comparison_status": "strictly_better_verified",
                "citation": "Test 2020",
            },
        )
        with self.assertRaisesRegex(
            dp.ProvenanceValidationError, r"current_incumbent\.cost \(60\) < published value \(60\)"
        ):
            dp.validate_document(_wrap_doc([rec1]))

        rec2 = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "NEW_INSTANCE_RECORD"],
            best_comparable_published_result={
                "value": 65,
                "comparison_status": "strictly_better_unverified_citation",
                "citation": "Secondary snippet",
            },
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "strictly_better_verified"):
            dp.validate_document(_wrap_doc([rec2]))

    def test_known_result_reproduced_valid_and_rejections(self):
        ok_rec = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "KNOWN_RESULT_REPRODUCED"],
            best_comparable_published_result={
                "value": 60,
                "comparison_status": "matches_known_result",
                "citation": "Example 2020",
            },
        )
        dp.validate_document(_wrap_doc([ok_rec]))

        bad_rec = copy.deepcopy(ok_rec)
        bad_rec["best_comparable_published_result"]["value"] = 59
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "KNOWN_RESULT_REPRODUCED"):
            dp.validate_document(_wrap_doc([bad_rec]))

        conflict = copy.deepcopy(ok_rec)
        conflict["classifications"].append("NEW_INSTANCE_RECORD")
        with self.assertRaises(dp.ProvenanceValidationError):
            dp.validate_document(_wrap_doc([conflict]))

    def test_proven_optimal_requires_proof_zero_gap_and_falsification(self):
        rec_no_lb = _make_valid_record(classifications=["VERIFIED_IMPROVEMENT", "PROVEN_OPTIMAL"])
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "PROVEN_OPTIMAL"):
            dp.validate_document(_wrap_doc([rec_no_lb]))

        rec_no_falsification = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "CERTIFIED_LOWER_BOUND", "PROVEN_OPTIMAL"],
            formal_lower_bound={
                "value": 60,
                "proof_ref": "checkers/lean/Test.lean",
                "theorem": "Test.lb_sound",
                "axioms": ["propext"],
                "status": "verified",
            },
            remaining_gap=0,
            falsification_signoff=False,
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "falsification_signoff"):
            dp.validate_document(_wrap_doc([rec_no_falsification]))

        rec_nonzero_gap = copy.deepcopy(rec_no_falsification)
        rec_nonzero_gap["formal_lower_bound"]["value"] = 55
        rec_nonzero_gap["remaining_gap"] = 5
        rec_nonzero_gap["falsification_signoff"] = True
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "remaining_gap"):
            dp.validate_document(_wrap_doc([rec_nonzero_gap]))

        rec_ok = copy.deepcopy(rec_no_falsification)
        rec_ok["falsification_signoff"] = True
        dp.validate_document(_wrap_doc([rec_ok]))

    def test_reject_nonstandard_axiom_in_lower_bound(self):
        rec = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "CERTIFIED_LOWER_BOUND"],
            formal_lower_bound={
                "value": 50,
                "proof_ref": "checkers/lean/Test.lean",
                "theorem": "Test.lb_sound",
                "axioms": ["Lean.ofReduceBool"],
                "status": "verified",
            },
            remaining_gap=10,
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "non-standard axioms"):
            dp.validate_document(_wrap_doc([rec]))

    def test_reject_hardware_speedup_claim_from_proxy_metric(self):
        rec = _make_valid_record(
            hardware_evidence={
                "measured_gpu_speedup": False,
                "hardware_speedup_claimed": True,
                "status": "modeled_only",
                "notes": "Claiming GPU speedup from proxy metric.",
            }
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "hardware_speedup_claimed"):
            dp.validate_document(_wrap_doc([rec]))

    def test_reject_non_causal_training_speedup_claim(self):
        rec = _make_valid_record()
        rec["cost_model"]["causal_executability"] = "NON_CAUSAL_SIMULTANEOUS"
        rec["cost_model"]["claims_causal_training_speedup"] = True
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "non-causal"):
            dp.validate_document(_wrap_doc([rec]))

    def test_reject_generalised_and_independently_reviewed_without_evidence(self):
        rec_gen = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "GENERALISED_CONSTRUCTION"]
        )
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "GENERALISED_CONSTRUCTION"):
            dp.validate_document(_wrap_doc([rec_gen]))

        rec_ind = _make_valid_record(
            classifications=["VERIFIED_IMPROVEMENT", "INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE"],
            independent_replication_status="single_operator_lean_replayed",
            independent_review_signoff=True,
        )
        with self.assertRaisesRegex(
            dp.ProvenanceValidationError, "INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE"
        ):
            dp.validate_document(_wrap_doc([rec_ind]))

    def test_reject_summary_count_mismatch(self):
        doc = _wrap_doc([_make_valid_record()], include_summary=True)
        doc["summary_counts"]["by_classification"]["PROVEN_OPTIMAL"] = 1
        with self.assertRaisesRegex(dp.ProvenanceValidationError, "summary_counts"):
            dp.validate_document(doc)

    def test_cli_and_live_discovery_classifications_json(self):
        doc = dp.load_classifications_strict(dp.DEFAULT_CLASSIFICATIONS_PATH)
        summary = dp.validate_document(doc)
        self.assertEqual(summary["total_records"], 38)
        self.assertEqual(summary["by_classification"]["VERIFIED_IMPROVEMENT"], 38)
        self.assertEqual(summary["by_classification"]["KNOWN_RESULT_REPRODUCED"], 1)
        self.assertEqual(summary["by_classification"]["PROVEN_OPTIMAL"], 6)
        self.assertEqual(summary["by_classification"]["CERTIFIED_LOWER_BOUND"], 6)
        self.assertEqual(summary["by_classification"]["NOVELTY_UNDER_REVIEW"], 10)
        self.assertEqual(summary["by_classification"]["NEW_INSTANCE_RECORD"], 0)
        self.assertEqual(summary["by_classification"]["GENERALISED_CONSTRUCTION"], 0)
        self.assertEqual(
            summary["by_classification"]["INDEPENDENTLY_REVIEWED_RESEARCH_ADVANCE"], 0
        )

        by_case = {r["case_id"]: r for r in doc["records"]}
        # Canonical calibration example
        self.assertIn("KNOWN_RESULT_REPRODUCED", by_case["ML002-3"]["classifications"])
        self.assertEqual(by_case["ML002-3"]["current_incumbent"]["cost"], 26)
        self.assertEqual(by_case["ML002-3"]["best_comparable_published_result"]["value"], 26)

        # ML014 non-causal findings recorded accurately
        for cid, leak_cnt, rank in (("ML014-2", 15, 31), ("ML014-3", 16, 43)):
            rec = by_case[cid]
            self.assertEqual(rec["current_incumbent"]["cost"], rank)
            self.assertEqual(rec["cost_model"]["causal_executability"], "NON_CAUSAL_SIMULTANEOUS")
            self.assertFalse(rec["cost_model"]["claims_causal_training_speedup"])
            self.assertEqual(rec["cost_model"]["causal_leak_term_count"], leak_cnt)

        # ML061/ML062 confirmed PROVEN_OPTIMAL after Lean 4.14.0 + independent falsification sign-off
        for cid in ("ML061-1", "ML061-2", "ML061-3", "ML062-1", "ML062-2", "ML062-3"):
            rec = by_case[cid]
            self.assertIn("PROVEN_OPTIMAL", rec["classifications"])
            self.assertIn("CERTIFIED_LOWER_BOUND", rec["classifications"])
            self.assertIsNotNone(rec["formal_lower_bound"])
            self.assertEqual(rec["remaining_gap"], 0)
            self.assertTrue(rec["falsification_signoff"])

        # No record claims measured GPU speedup
        for rec in doc["records"]:
            self.assertFalse(rec["hardware_evidence"]["measured_gpu_speedup"])
            self.assertFalse(rec["hardware_evidence"]["hardware_speedup_claimed"])

        # CLI check exits 0
        rc = dp.main(["--check", "--summary", "--path", str(dp.DEFAULT_CLASSIFICATIONS_PATH)])
        self.assertEqual(rc, 0)


if __name__ == "__main__":
    unittest.main()
