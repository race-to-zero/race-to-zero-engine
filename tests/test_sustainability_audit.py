# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/sustainability_audit.py."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.sustainability_audit import (  # noqa: E402
    build_sustainability_audit,
    main as audit_main,
    render_markdown_summary,
)


class TestSustainabilityAudit(unittest.TestCase):
    def _sample_inputs(self) -> tuple[list[dict], dict, dict, dict]:
        open_races = {
            "races": [
                {
                    "race_id": "R01",
                    "spec_version": 2,
                    "activation_status": "open",
                    "checker_family": "ArithmeticCircuit",
                    "alg_submode": "arith",
                    "difficulty_tier": 3,
                    "cases": [
                        {"case_id": "R01-1", "baseline_cost": 100, "reference_cost": 80},
                        {"case_id": "R01-2", "baseline_cost": 100, "reference_cost": 85},
                        {"case_id": "R01-3", "baseline_cost": 100, "reference_cost": 90},
                    ],
                },
                {
                    "race_id": "R02",
                    "spec_version": 1,
                    "activation_status": "open",
                    "checker_family": "ComparatorNetwork",
                    "alg_submode": "topk",
                    "difficulty_tier": 4,
                    "cases": [
                        {"case_id": "R02-1", "baseline_cost": 40, "reference_cost": 30},
                        {"case_id": "R02-2", "baseline_cost": 50, "reference_cost": 35},
                        {"case_id": "R02-3", "baseline_cost": 60, "reference_cost": 40},
                    ],
                },
            ]
        }
        headroom = {
            "by_race_id": {
                "R01": {
                    "spec_version": 2,
                    "cases": [
                        {"case_id": "R01-1", "headroom_status": "HEADROOM_DEMONSTRATED"},
                        {"case_id": "R01-2", "headroom_status": "HEADROOM_UNKNOWN"},
                        {"case_id": "R01-3", "headroom_status": "HEADROOM_UNKNOWN"},
                    ],
                },
                "R02": {
                    "spec_version": 1,
                    "cases": [
                        {"case_id": "R02-1", "headroom_status": "PROVEN_OPTIMAL", "lower_bound": 30},
                        {"case_id": "R02-2", "headroom_status": "VERIFIER_LIMITED"},
                        {"case_id": "R02-3", "headroom_status": "HEADROOM_UNKNOWN"},
                    ],
                },
            }
        }
        saturation = {
            "cases": {
                "R01-2": {"race_id": "R01", "spec_version": 2, "case_id": "R01-2", "status_flags": ["SEARCH_PLATEAU"]},
                "R01-3": {"race_id": "R01", "spec_version": 2, "case_id": "R01-3", "status_flags": ["OPEN"]},
            }
        }
        events = [
            {
                "type": "race_registered",
                "race_id": "R01",
                "spec_version": 2,
                "recorded_at": "2026-12-29T10:00:00Z",
            },
            # Prior v1 event must NOT leak into active v2 metrics!
            {
                "type": "plan_evaluated",
                "event_id": "e0",
                "race_id": "R01",
                "spec_version": 1,
                "case_id": "R01-1",
                "owner_id": 99999,
                "agent_name": "OTHER",
                "authorship_mode": "human",
                "proof_verified": True,
                "case_costs": {"R01-1": 10},
                "recorded_at": "2026-12-28T10:00:00Z",
            },
            # Two different bird names sharing owner_id 39216971 MUST count as 1 owner!
            {
                "type": "plan_evaluated",
                "event_id": "e1",
                "race_id": "R01",
                "spec_version": 2,
                "case_id": "R01-1",
                "owner_id": 39216971,
                "agent_name": "ALBATROSS",
                "authorship_mode": "ai_assisted",
                "proof_verified": True,
                "case_costs": {"R01-1": 75},
                "recorded_at": "2026-12-29T10:05:00Z",
            },
            {
                "type": "plan_evaluated",
                "event_id": "e2",
                "race_id": "R01",
                "spec_version": 2,
                "case_id": "R01-1",
                "owner_id": 39216971,
                "agent_name": "KESTREL",
                "authorship_mode": "agent",
                "proof_verified": True,
                "case_costs": {"R01-1": 70},
                "recorded_at": "2026-12-29T10:25:00Z",
            },
            # R01-2: single submission + SEARCH_PLATEAU flag -> search_plateau (NOT formally_optimal!)
            {
                "type": "plan_evaluated",
                "event_id": "e3",
                "race_id": "R01",
                "spec_version": 2,
                "case_id": "R01-2",
                "owner_id": 39216971,
                "agent_name": "KESTREL",
                "authorship_mode": "agent",
                "proof_verified": True,
                "case_costs": {"R01-2": 85},
                "recorded_at": "2026-12-29T10:10:00Z",
            },
            # R01-3: single verified submission -> first_submission
            {
                "type": "plan_evaluated",
                "event_id": "e4",
                "race_id": "R01",
                "spec_version": 2,
                "case_id": "R01-3",
                "owner_id": 50267692,
                "agent_name": "",
                "authorship_mode": "ai_assisted",
                "proof_verified": True,
                "case_costs": {"R01-3": 88},
                "recorded_at": "2026-12-29T10:30:00Z",
            },
        ]
        return events, open_races, headroom, saturation

    def test_classifications_owner_dedup_timing_and_version_isolation(self) -> None:
        events, open_races, headroom, saturation = self._sample_inputs()
        report = build_sustainability_audit(
            ledger_events=events,
            open_races_doc=open_races,
            headroom_report=headroom,
            saturation_registry=saturation,
            ledger_source="unit-test",
            now_utc=datetime(2026, 12, 29, 12, 0, tzinfo=timezone.utc),
        )
        s = report["summary"]
        self.assertEqual(s["archived_prior_version_events"], 1)
        self.assertEqual(s["matched_open_case_events"], 4)
        self.assertEqual(s["multi_owner_cases"], 0)
        self.assertEqual(s["repeated_improvement_cases"], 1)
        self.assertEqual(
            s["classification_counts"],
            {
                "unattempted": 1,
                "first_submission": 1,
                "active_improvement": 1,
                "search_plateau": 1,
                "verifier_limited": 1,
                "formally_optimal": 1,
            },
        )
        by_cid = {c["case_id"]: c for c in report["cases"]}
        # ALBATROSS + KESTREL share owner_id 39216971 -> strictly 1 distinct owner!
        self.assertEqual(by_cid["R01-1"]["distinct_owner_count"], 1)
        self.assertEqual(by_cid["R01-1"]["owner_ids"], ["39216971"])
        self.assertEqual(by_cid["R01-1"]["improvement_steps"], 2)
        self.assertEqual(by_cid["R01-1"]["incumbent_cost"], 70)
        self.assertEqual(by_cid["R01-1"]["time_to_first_improvement_seconds"], 300.0)
        self.assertEqual(by_cid["R01-1"]["median_inter_improvement_seconds"], 1200.0)
        # SEARCH_PLATEAU never classified as formally_optimal!
        self.assertEqual(by_cid["R01-2"]["classification"], "search_plateau")
        # PROVEN_OPTIMAL strictly comes from headroom_report!
        self.assertEqual(by_cid["R02-1"]["classification"], "formally_optimal")
        self.assertEqual(by_cid["R02-2"]["classification"], "verifier_limited")
        self.assertEqual(by_cid["R02-3"]["classification"], "unattempted")
        # ArithmeticCircuit flagged (3/3 attempted, 1/3 repeated = 0.33, avg B->R gap = 15% <= 20%)!
        triv = {t["checker_family"]: t for t in report["trivialized_families"]}
        self.assertIn("ArithmeticCircuit", triv)
        self.assertIn("shallow_baseline_to_reference_gap", triv["ArithmeticCircuit"]["reasons"])

        md = render_markdown_summary(report)
        self.assertIn("ALBATROSS and KESTREL", md)
        self.assertIn("PROVEN_OPTIMAL", md)

    def test_cli_outputs_json_and_markdown_and_keeps_ledger_zero(self) -> None:
        events, open_races, headroom, saturation = self._sample_inputs()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            lp = td_p / "ledger.jsonl"
            op = td_p / "open.json"
            hp = td_p / "hr.json"
            sp = td_p / "sat.json"
            jp = td_p / "out.json"
            mp = td_p / "out.md"
            lp.write_text("\n".join(json.dumps(e) for e in events) + "\n", encoding="utf-8")
            op.write_text(json.dumps(open_races), encoding="utf-8")
            hp.write_text(json.dumps(headroom), encoding="utf-8")
            sp.write_text(json.dumps(saturation), encoding="utf-8")
            rc = audit_main(
                [
                    "--ledger", str(lp),
                    "--open-races", str(op),
                    "--headroom", str(hp),
                    "--saturation", str(sp),
                    "--json-out", str(jp),
                    "--md-out", str(mp),
                ]
            )
            self.assertEqual(rc, 0)
            doc = json.loads(jp.read_text(encoding="utf-8"))
            self.assertEqual(doc["schema_version"], "rtz-sustainability-audit-v1")
            self.assertTrue(mp.is_file())
        self.assertEqual((REPO_ROOT / "events" / "ledger.jsonl").stat().st_size, 0)


if __name__ == "__main__":
    unittest.main()
