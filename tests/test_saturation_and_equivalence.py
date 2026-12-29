# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for canonical equivalence audit, saturation registry, and optimiser bench."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench.optimiser_saturation_bench import (  # noqa: E402
    AUTONOMOUS_PROMOTION_ENABLED,
    CLASSIFICATION,
    run_saturation_benchmark,
)
from tools.equivalence_audit import audit_equivalences  # noqa: E402
from tools.saturation_registry import (  # noqa: E402
    ALL_ORTHOGONAL_STATUS_FLAGS,
    build_saturation_registry,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
REGISTRY_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"


class TestEquivalenceAudit(unittest.TestCase):
    def test_detects_real_c06_vs_i02_constraint_variants(self) -> None:
        doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        rep = audit_equivalences(doc)
        self.assertGreater(rep["total_cases_audited"], 0)
        self.assertGreaterEqual(rep["constraint_variant_groups"], 3)

        found_pairs = {
            tuple(g["member_case_ids"])
            for g in rep["equivalence_groups"]
            if g["relationship"] == "constraint_variant"
        }
        for pair in (("C06-1", "I02-1"), ("C06-2", "I02-2"), ("C06-3", "I02-3")):
            self.assertIn(pair, found_pairs, f"Expected {pair} in constraint_variant groups")

        # Verify max_l1 is recorded as the exact constraint difference.
        c06_1_grp = next(
            g for g in rep["equivalence_groups"] if tuple(g["member_case_ids"]) == ("C06-1", "I02-1")
        )
        self.assertIn("max_l1", c06_1_grp["constraint_differences"])

    def test_detects_proven_equivalent_and_row_permutation(self) -> None:
        synthetic = {
            "races": [
                {
                    "race_id": "X01",
                    "spec_version": 1,
                    "checker_family": "ArithmeticCircuit",
                    "alg_block": "dag",
                    "alg_submode": "linear",
                    "cases": [
                        {
                            "case_id": "X01-1",
                            "spec_data": {"num_inputs": 2, "matrix_W": [[1, 2], [3, 4]], "max_l1": 10, "max_ops": 8},
                        }
                    ],
                },
                {
                    "race_id": "X02",
                    "spec_version": 1,
                    "checker_family": "ArithmeticCircuit",
                    "alg_block": "dag",
                    "alg_submode": "linear",
                    "cases": [
                        {
                            "case_id": "X02-1",
                            "spec_data": {"num_inputs": 2, "matrix_W": [[3, 4], [1, 2]], "max_l1": 10, "max_ops": 8},
                        }
                    ],
                },
            ]
        }
        rep = audit_equivalences(synthetic)
        self.assertEqual(rep["proven_equivalent_groups"], 1)
        self.assertEqual(rep["duplicate_percentage"], 50.0)


class TestSaturationRegistry(unittest.TestCase):
    def test_plateau_consensus_elapsed_and_unverified_lead_never_prove_optimal(self) -> None:
        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        # Pick one guaranteed-open case (O02-1).
        target = next(r for r in open_doc["races"] if r["race_id"] == "O02")
        sub_open = {"races": [copy.deepcopy(target)]}
        reg = build_saturation_registry(
            sub_open,
            headroom_doc={"by_race_id": {}},
            unverified_leads={
                "O02-1": {
                    "claimed_lower_bound": 31,
                    "source_ref": "issue#290",
                    "note": "Informal claim only.",
                }
            },
            search_signals={
                "O02-1": {
                    "eval_count": 999_999_999,
                    "agent_consensus": True,
                    "elapsed_hours": 500.0,
                    "stalled": True,
                }
            },
        )
        c1 = reg["cases"]["O02-1"]
        self.assertIn("OPEN", c1["status_flags"])
        self.assertIn("SEARCH_PLATEAU", c1["status_flags"])
        self.assertIn("LOWER_BOUND_PENDING", c1["status_flags"])
        self.assertNotIn("PROVEN_OPTIMAL", c1["status_flags"])
        self.assertEqual(c1["lifecycle_state"], "open")
        self.assertEqual(c1["unverified_lower_bound_lead"]["evidence_status"], "unverified_lead")

    def test_full_registry_all_8_flags_and_telemetry(self) -> None:
        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        reg_doc = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        hr_doc = json.loads(HEADROOM_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as td:
            ledger = Path(td) / "ledger.jsonl"
            ledger.write_text(
                "\n".join(
                    [
                        json.dumps({
                            "type": "plan_evaluated",
                            "race_id": "O02",
                            "case_id": "O02-1",
                            "work_cost": 31,
                            "authorship_mode": "ai_assisted",
                            "recorded_at": "2026-12-28T10:00:00Z",
                        }),
                        json.dumps({
                            "type": "plan_evaluated",
                            "race_id": "O02",
                            "case_id": "O02-1",
                            "work_cost": 31,
                            "authorship_mode": "agent",
                            "recorded_at": "2026-12-29T10:00:00Z",
                        }),
                        json.dumps({
                            "type": "plan_evaluated",
                            "race_id": "O02",
                            "case_id": "O02-1",
                            "work_cost": 31,
                            "authorship_mode": "agent",
                            "recorded_at": "2026-12-29T12:00:00Z",
                        }),
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            sat = build_saturation_registry(
                open_doc,
                registry_doc=reg_doc,
                headroom_doc=hr_doc,
                ledger_path=ledger,
            )
        self.assertEqual(sat["all_status_flags"], list(ALL_ORTHOGONAL_STATUS_FLAGS))
        self.assertEqual(len(sat["all_status_flags"]), 8)
        self.assertIn("SEARCH_PLATEAU", sat["cases"]["O02-1"]["status_flags"])
        self.assertNotIn("PROVEN_OPTIMAL", sat["cases"]["O02-1"]["status_flags"])
        ih = sat["inventory_health"]
        for key in (
            "search_ready_cases",
            "saturated_or_plateau_cases",
            "formally_optimal_cases",
            "verifier_limited_cases",
            "equivalent_instance_pct",
            "lower_bound_coverage_pct",
            "tier_distribution",
            "estimated_inventory_days_at_current_rate",
            "recommended_next_action",
        ):
            self.assertIn(key, ih)


class TestOptimiserSaturationBench(unittest.TestCase):
    def test_determinism_safety_and_metrics(self) -> None:
        self.assertFalse(AUTONOMOUS_PROMOTION_ENABLED)
        self.assertEqual(CLASSIFICATION, "private_development_evidence_non_competitive")
        r1 = run_saturation_benchmark(seeds=(7, 13), budget_small=40, budget_scaled=50)
        r2 = run_saturation_benchmark(seeds=(7, 13), budget_small=40, budget_scaled=50)
        self.assertFalse(r1["autonomous_promotion_enabled"])
        self.assertEqual(r1["classification"], CLASSIFICATION)
        for opt in ("random_search", "hill_climb", "sa_archive"):
            s1 = r1["summary_by_optimiser"][opt]
            s2 = r2["summary_by_optimiser"][opt]
            # Timing field can fluctuate slightly; deterministic metrics must match verbatim.
            for k in (
                "mean_fixed_budget_gain_pct",
                "evals_to_first_improvement_mean",
                "plateau_escape_rate_mean",
                "cross_family_transfer_delta_pct",
                "archive_diversity_mean",
                "seed_robustness_std_pct",
                "scale_generalisation_ratio",
            ):
                self.assertIn(k, s1)
                self.assertEqual(s1[k], s2[k], f"Non-deterministic metric {opt}.{k}")


if __name__ == "__main__":
    unittest.main()
