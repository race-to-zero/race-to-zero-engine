# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CI regression gate tests for verifier-limited optimality & saturation audit (#422)."""

from __future__ import annotations

import unittest

from tools.optimality import (
    VERIFIER_LIMITED_NOTICE,
    assess_search_space_status,
)
from tools.saturation_audit import check_no_unmarked_saturated_cases


class TestSaturationGate(unittest.TestCase):
    def test_verifier_limited_never_auto_closes_and_requires_evidence(self) -> None:
        # Missing evidence must fail closed.
        with self.assertRaisesRegex(ValueError, "restricted_bound_evidence"):
            assess_search_space_status(
                lifecycle_state="open",
                lower_cost=None,
                upper_cost=102,
                has_unrestricted_verifier=False,
                restricted_lower_bound=102,
                restricted_bound_evidence=None,
            )

        # Valid restricted-bound evidence yields verifier_limited (NEVER globally_optimal/closed).
        res = assess_search_space_status(
            lifecycle_state="open",
            lower_cost=None,
            upper_cost=102,
            has_unrestricted_verifier=False,
            restricted_lower_bound=102,
            restricted_bound_evidence={
                "method": "exact_bellman_dp_topk_cert",
                "evidence_ref": "tools/o02_restricted_minima.py",
            },
        )
        self.assertEqual(res["search_space_status"], "verifier_limited")
        self.assertEqual(res["notice"], VERIFIER_LIMITED_NOTICE)

        # Without restricted exhaustion, lack of unrestricted verifier is potentially_verifier_limited.
        pot = assess_search_space_status(
            lifecycle_state="open",
            lower_cost=None,
            upper_cost=292,
            has_unrestricted_verifier=False,
        )
        self.assertEqual(pot["search_space_status"], "potentially_verifier_limited")

        # Full-space equality yields globally_optimal / closed.
        opt = assess_search_space_status(
            lifecycle_state="optimal",
            lower_cost=3,
            upper_cost=3,
            has_unrestricted_verifier=True,
        )
        self.assertEqual(opt["search_space_status"], "globally_optimal")

    def test_saturation_gate_blocks_unmarked_and_mislabelled_cases(self) -> None:
        # Unmarked O02-2 exhausted under TopKCert MUST fail closed!
        unmarked = [
            {
                "id": "O02",
                "lifecycle_state": "open",
                "search_space_status": "open",
                "lower_bound": None,
                "aggregate_incumbent_cost": 429,
                "case_incumbents": {
                    "O02-2": {"cost": 102, "search_space_status": "open"},
                },
            }
        ]
        findings = [
            {
                "race_id": "O02",
                "case_id": "O02-2",
                "restricted_lower_bound": 102,
                "incumbent_cost": 102,
                "has_unrestricted_verifier": False,
            }
        ]
        bad = check_no_unmarked_saturated_cases(unmarked, saturation_findings=findings)
        self.assertFalse(bad["ok"])
        self.assertTrue(any("unmarked verifier exhaustion" in e for e in bad["errors"]))

        # Properly marked verifier_limited passes with explicit accessible notice warning.
        marked = [
            {
                "id": "O02",
                "lifecycle_state": "open",
                "search_space_status": "potentially_verifier_limited",
                "lower_bound": None,
                "aggregate_incumbent_cost": 429,
                "case_incumbents": {
                    "O02-2": {"cost": 102, "search_space_status": "verifier_limited"},
                },
            }
        ]
        ok = check_no_unmarked_saturated_cases(marked, saturation_findings=findings)
        self.assertTrue(ok["ok"])
        self.assertTrue(any(VERIFIER_LIMITED_NOTICE in w for w in ok["warnings"]))

        # Mislabelled optimal/closed on verifier_limited MUST fail closed!
        fake_opt = [
            {
                "id": "O02",
                "lifecycle_state": "optimal",
                "search_space_status": "verifier_limited",
                "lower_bound": None,
                "aggregate_incumbent_cost": 429,
                "case_incumbents": {
                    "O02-2": {"cost": 102, "search_space_status": "globally_optimal"},
                },
            }
        ]
        bad_opt = check_no_unmarked_saturated_cases(fake_opt, saturation_findings=findings)
        self.assertFalse(bad_opt["ok"])
        self.assertEqual(len(bad_opt["errors"]), 2)

    def test_community_solved_proven_optimal_matches_theorems_and_fails_on_tamper(self) -> None:
        ml061 = {
            "id": "ML061",
            "spec_version": 1,
            "lifecycle_state": "optimal",
            "search_space_status": "formally_optimal",
            "lower_bound": 17,
            "aggregate_incumbent_cost": 31,
            "case_incumbents": {
                "ML061-1": {
                    "cost": 8,
                    "lower_bound": 5,
                    "lower_bound_theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_1_lower_bound_5",
                    "search_space_status": "formally_optimal",
                },
                "ML061-2": {
                    "cost": 11,
                    "lower_bound": 5,
                    "lower_bound_theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_2_lower_bound_5",
                    "search_space_status": "formally_optimal",
                },
                "ML061-3": {
                    "cost": 12,
                    "lower_bound": 7,
                    "lower_bound_theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_3_lower_bound_7",
                    "search_space_status": "formally_optimal",
                },
            },
        }
        self.assertTrue(check_no_unmarked_saturated_cases([ml061])["ok"])

        tampered_lb = {**ml061, "lower_bound": 16}
        self.assertFalse(check_no_unmarked_saturated_cases([tampered_lb])["ok"])

        tampered_thm = {
            **ml061,
            "case_incumbents": {
                **ml061["case_incumbents"],
                "ML061-1": {
                    **ml061["case_incumbents"]["ML061-1"],
                    "lower_bound_theorem": "RaceToZero.Fake.theorem",
                },
            },
        }
        self.assertFalse(check_no_unmarked_saturated_cases([tampered_thm])["ok"])


if __name__ == "__main__":
    unittest.main()
