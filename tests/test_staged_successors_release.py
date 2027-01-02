# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for staged-successor cleanup, ML130/ML131 activation, and 7 new v2 successors."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from challenges.packages import validate_challenge_package
from challenges.provenance.validator import get_cleared_clean_room_specs
from checkers import replay
from checkers.bean import sbean
from tools.audit_headroom import HEADROOM_REPORT_PATH, OPEN_RACES_PATH, READINESS_MATRIX_PATH
from tools.challenge_linter import lint_race_package
from tools.replenishment import (
    compute_velocity_replenishment_scores,
    load_ledger_events,
    run_replenishment_staging,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
STAGED_DIR = REPO_ROOT / "challenges" / "staged_successors"
RELEASE_ENTRIES_PATH = REPO_ROOT / "challenges" / "successors_release_entries.json"

LIVE_M4_V2_RACES: tuple[str, ...] = ("H05", "I05", "I06", "K04", "N06", "S02", "S03")
NEW_V2_SUCCESSORS: tuple[str, ...] = ("ML013", "ML025", "ML026", "ML029", "ML051", "ML064", "ML105")
NEW_V1_ACTIVATED: tuple[str, ...] = ("ML130", "ML131")
ALLOWED_AXIOMS: frozenset[str] = frozenset({"Classical.choice", "Quot.sound", "propext"})


def _has_lean() -> bool:
    if shutil.which("lean"):
        return True
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    return elan_lean.is_file()


def _fingerprint(checker_family: str, alg_submode: object, spec_data: dict) -> str:
    payload = {"checker_family": checker_family, "alg_submode": alg_submode, "spec_data": spec_data}
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


class TestStagedSuccessorsRelease(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        cls.by_id = {str(r["race_id"]): r for r in cls.open_doc["races"]}
        cls.hr_doc = json.loads(HEADROOM_REPORT_PATH.read_text(encoding="utf-8"))
        cls.rm_doc = json.loads(READINESS_MATRIX_PATH.read_text(encoding="utf-8"))
        cls.rm_by_id = {str(r["race_id"]): r for r in cls.rm_doc.get("races", [])}
        cls.cleared = get_cleared_clean_room_specs()

    def test_zero_stale_staged_successors_already_open(self) -> None:
        """challenges/staged_successors/ must never contain a (race_id, spec_version) already open."""
        rep = json.loads((STAGED_DIR / "replenishment_report.json").read_text(encoding="utf-8"))
        self.assertFalse(rep["auto_activated"])
        self.assertEqual(rep["staged_count"], 0)
        self.assertEqual(rep["staged"], [])
        superseded_ids = {row["race_id"] for row in rep.get("skipped_already_open", [])}
        self.assertEqual(superseded_ids, set(LIVE_M4_V2_RACES))

        for child in STAGED_DIR.iterdir():
            if not child.is_dir():
                continue
            rid = child.name
            for ver_dir in child.iterdir():
                if not ver_dir.is_dir() or not ver_dir.name.startswith("v"):
                    continue
                sv = int(ver_dir.name[1:])
                live = self.by_id.get(rid)
                if live is not None:
                    self.assertGreater(
                        sv,
                        int(live["spec_version"]),
                        f"Stale staged successor {rid} v{sv} collides with already-open {rid} v{live['spec_version']}",
                    )

    def test_replenishment_refuses_to_stage_already_open_version(self) -> None:
        sat = {
            "races": [
                {"race_id": "H05", "spec_version": 1, "checker_family": "ArithmeticCircuit", "status_flags": ["PROVEN_OPTIMAL"], "difficulty_tier": 3},
                {"race_id": "S02", "spec_version": 1, "checker_family": "ArithmeticCircuit", "alg_submode": "linear", "status_flags": ["PROVEN_OPTIMAL"], "difficulty_tier": 3},
            ],
            "inventory_health": {"tier_distribution": {"tier_1": 20, "tier_2": 20, "tier_3": 20, "tier_4": 20}},
        }
        with tempfile.TemporaryDirectory() as td:
            rep = run_replenishment_staging(
                saturation_registry=sat,
                equivalence_registry={"equivalence_groups": []},
                open_races=self.open_doc,
                staging_dir=Path(td) / "staged",
                max_staged=5,
            )
            self.assertEqual(rep["staged_count"], 0)
            self.assertEqual(rep["skipped_already_open_count"], 2)
            skipped = {r["race_id"] for r in rep["skipped_already_open"]}
            self.assertEqual(skipped, {"H05", "S02"})

    def test_live_m4_v2_packages_preserved_and_v1_intact(self) -> None:
        for rid in LIVE_M4_V2_RACES:
            with self.subTest(race=rid):
                entry = self.by_id[rid]
                self.assertEqual(entry["version"], "v2")
                self.assertEqual(int(entry["spec_version"]), 2)
                self.assertEqual(entry["activation_status"], "open")
                # Confirm genuine M4 contracts were NOT downgraded to synthetic 12->9 drafts
                self.assertGreaterEqual(int(entry["baseline_total_cost"]), 48)
                self.assertTrue((REPO_ROOT / "challenges" / rid / "v1" / "cases.json").is_file())
                lint = lint_race_package(
                    entry,
                    headroom_report=self.hr_doc,
                    readiness_by_id=self.rm_by_id,
                    cleared_specs=self.cleared,
                )
                self.assertTrue(lint["ok"], f"{rid} v2 linter failed: {lint['failed_checks']}")

    def test_ml130_ml131_open_and_ml132_honestly_excluded(self) -> None:
        for rid in NEW_V1_ACTIVATED:
            with self.subTest(race=rid):
                self.assertIn(rid, self.by_id)
                entry = self.by_id[rid]
                self.assertEqual(entry["version"], "v1")
                self.assertEqual(entry["activation_status"], "open")
                self.assertEqual(entry["lifecycle_state"], "open")
                lint = lint_race_package(
                    entry,
                    headroom_report=self.hr_doc,
                    readiness_by_id=self.rm_by_id,
                    cleared_specs=self.cleared,
                )
                self.assertTrue(lint["ok"], f"{rid} v1 linter failed: {lint['failed_checks']}")

        # ML132 v1 must NOT be opened as open-search while marked regression_benchmark_do_not_activate_as_open_search
        self.assertNotIn("ML132", self.by_id)
        ml132_ev = json.loads((REPO_ROOT / "challenges" / "ML132" / "v1" / "evidence_record.json").read_text(encoding="utf-8"))
        self.assertEqual(ml132_ev.get("disposition"), "regression_benchmark_do_not_activate_as_open_search")

    def test_seven_new_v2_successors_open_validated_and_v1_preserved(self) -> None:
        for rid in NEW_V2_SUCCESSORS:
            with self.subTest(race=rid):
                # Historical v1 preserved intact
                v1_dir = REPO_ROOT / "challenges" / rid / "v1"
                self.assertTrue((v1_dir / "cases.json").is_file(), f"{rid} v1/cases.json missing")
                self.assertTrue((v1_dir / "challenge.toml").is_file(), f"{rid} v1/challenge.toml missing")

                # v2 open in open_races.json
                entry = self.by_id[rid]
                self.assertEqual(entry["version"], "v2")
                self.assertEqual(int(entry["spec_version"]), 2)
                self.assertEqual(entry.get("supersedes_version"), 1)
                self.assertEqual(entry["activation_status"], "open")
                self.assertEqual(entry["lifecycle_state"], "open")
                self.assertTrue(entry["bot_eligible"])

                pkg_dir = REPO_ROOT / entry["package_path"]
                validate_challenge_package(pkg_dir)
                lint = lint_race_package(
                    entry,
                    headroom_report=self.hr_doc,
                    readiness_by_id=self.rm_by_id,
                    cleared_specs=self.cleared,
                )
                self.assertTrue(lint["ok"], f"{rid} v2 linter failed: {lint['failed_checks']}")

                # Verify all 3 baselines, all 3 references, SHA-256 digests, and negative tamper fixture
                ev = json.loads((pkg_dir / "evidence_record.json").read_text(encoding="utf-8"))
                ev_by_case = {str(x["case_id"]): x for x in ev["lean_verification"]["verified_cases"]}
                self.assertEqual(len(entry["cases"]), 3)
                for c in entry["cases"]:
                    cid = c["case_id"]
                    self.assertTrue(cid.startswith(f"{rid}-v2-"), f"Unexpected v2 case_id {cid}")
                    self.assertLess(int(c["reference_cost"]), int(c["baseline_cost"]))
                    for label, sf in (
                        ("baseline", pkg_dir / "baselines" / f"baseline_{cid}.sbean"),
                        ("reference", pkg_dir / "examples" / f"reference_{cid}.sbean"),
                    ):
                        raw = sf.read_text(encoding="utf-8")
                        sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
                        self.assertEqual(sha, ev_by_case[cid][f"{label}_sbean_sha256"])
                        v = sbean.validate_sbean(raw, open_races_path=OPEN_RACES_PATH)
                        self.assertTrue(v.valid, f"{sf}: {v.reason}")
                        low = sbean.lower_sbean_to_race_ir(raw, open_races_path=OPEN_RACES_PATH)
                        ok, cost, err, _, _, _ = replay._build_open_race_snippet(entry, low.ir_dict["plan"])
                        self.assertTrue(ok, f"{sf}: {err}")
                        self.assertEqual(cost, int(c[f"{label}_cost"]))

                inv_raw = (pkg_dir / "tests" / "invalid_case1.sbean").read_text(encoding="utf-8")
                try:
                    vi = sbean.validate_sbean(inv_raw, open_races_path=OPEN_RACES_PATH)
                    if vi.valid:
                        low_i = sbean.lower_sbean_to_race_ir(inv_raw, open_races_path=OPEN_RACES_PATH)
                        ok_i, _, _, _, _, _ = replay._build_open_race_snippet(entry, low_i.ir_dict["plan"])
                        self.assertFalse(ok_i, f"{rid} v2 negative fixture unexpectedly accepted")
                except sbean.SBeanError:
                    pass

    def test_zero_duplicate_fingerprints_and_delta_export_consistent(self) -> None:
        # Check unique structural fingerprints across all 9 activated races vs entire open_races.json + frozen v1
        activated = set(NEW_V2_SUCCESSORS) | set(NEW_V1_ACTIVATED)
        existing_fps: dict[str, str] = {}
        for r in self.open_doc["races"]:
            if r["race_id"] in activated:
                continue
            for c in r.get("cases") or []:
                existing_fps[_fingerprint(str(r["checker_family"]), r.get("alg_submode"), c["spec_data"])] = (
                    f"{r['race_id']} {r['version']} {c['case_id']}"
                )
        for rid in NEW_V2_SUCCESSORS:
            v1_doc = json.loads((REPO_ROOT / "challenges" / rid / "v1" / "cases.json").read_text(encoding="utf-8"))
            for c in v1_doc.get("cases") or []:
                existing_fps[_fingerprint(str(v1_doc["checker_family"]), v1_doc.get("alg_submode"), c["spec_data"])] = (
                    f"{rid} v1 {c['case_id']}"
                )

        for rid in sorted(activated):
            r = self.by_id[rid]
            for c in r["cases"]:
                fp = _fingerprint(str(r["checker_family"]), r.get("alg_submode"), c["spec_data"])
                self.assertNotIn(fp, existing_fps, f"{c['case_id']} duplicates {existing_fps.get(fp)}")
                existing_fps[fp] = f"{rid} {r['version']} {c['case_id']}"

        # Verify standalone delta export matches open_races.json entries cleanly
        delta = json.loads(RELEASE_ENTRIES_PATH.read_text(encoding="utf-8"))
        self.assertEqual(delta["entry_count"], len(activated))
        self.assertEqual(delta["case_count"], len(activated) * 3)
        delta_by_id = {e["race_id"]: e for e in delta["entries"]}
        self.assertEqual(set(delta_by_id.keys()), activated)
        for rid, e in delta_by_id.items():
            self.assertEqual(e["version"], self.by_id[rid]["version"])
            self.assertEqual(e["reference_total_cost"], self.by_id[rid]["reference_total_cost"])

    def test_velocity_aware_replenishment_scoring_honest_and_responsive(self) -> None:
        """Velocity-aware replenishment scores remaining opportunities, improvement magnitude, first-record velocity, and contributor activity."""
        # 1. Live repo state (empty production ledger => zero fabricated activity!)
        live_ledger = load_ledger_events()
        live_scores = compute_velocity_replenishment_scores(
            open_races=self.open_doc,
            headroom_report=self.hr_doc,
            ledger_events=live_ledger,
            now_utc="2027-01-02T12:00:00Z",
        )
        self.assertFalse(live_scores["auto_activated"])
        self.assertEqual(live_scores["schema_version"], "rtz-velocity-replenishment-v1")
        expected_productive = int(self.hr_doc["assignable_cases"])
        self.assertGreaterEqual(live_scores["total_remaining_productive_cases"], expected_productive)
        self.assertGreaterEqual(live_scores["total_remaining_productive_cases"], 820)
        by_fam = {row["checker_family"]: row for row in live_scores["families"]}
        self.assertIn("PolyDAGApprox", by_fam)
        self.assertIn("DynamicMaskCover", by_fam)
        self.assertEqual(by_fam["DynamicMaskCover"]["remaining_productive_search_opportunities"], 9)
        if not live_ledger:
            for row in live_scores["families"]:
                self.assertEqual(row["contributor_activity"]["distinct_active_contributors"], 0)
                self.assertEqual(row["first_record_velocity"]["first_records_in_window"], 0)
                self.assertEqual(row["recent_improvement_magnitude"]["strict_step_count"], 0)

        # 2. Synthetic active ledger: hot family with rapid first records & active contributors gets higher priority and higher rolling reserve!
        syn_open = {
            "races": [
                {
                    "race_id": "HOT01", "spec_version": 1, "checker_family": "HotFamily", "lifecycle_state": "open",
                    "cases": [
                        {"case_id": "HOT01-1", "baseline_cost": 100, "reference_cost": 80, "lifecycle_state": "open", "headroom_status": "HEADROOM_UNKNOWN", "bot_eligible": True},
                        {"case_id": "HOT01-2", "baseline_cost": 100, "reference_cost": 80, "lifecycle_state": "optimal", "headroom_status": "PROVEN_OPTIMAL", "bot_eligible": False},
                        {"case_id": "HOT01-3", "baseline_cost": 100, "reference_cost": 80, "lifecycle_state": "optimal", "headroom_status": "PROVEN_OPTIMAL", "bot_eligible": False},
                    ],
                },
                {
                    "race_id": "QUIET01", "spec_version": 1, "checker_family": "QuietFamily", "lifecycle_state": "open",
                    "cases": [
                        {"case_id": f"QUIET01-{i}", "baseline_cost": 100, "reference_cost": 80, "lifecycle_state": "open", "headroom_status": "HEADROOM_DEMONSTRATED", "bot_eligible": True}
                        for i in range(1, 10)
                    ],
                },
            ]
        }
        syn_ledger = [
            {"type": "plan_evaluated", "is_fixture": False, "proof_verified": True, "race_id": "HOT01", "spec_version": 1, "case_id": "HOT01-1", "work_cost": 60, "owner_id": "u1", "recorded_at": "2027-01-01T10:00:00Z"},
            {"type": "plan_evaluated", "is_fixture": False, "proof_verified": True, "race_id": "HOT01", "spec_version": 1, "case_id": "HOT01-1", "work_cost": 45, "owner_id": "u2", "recorded_at": "2027-01-01T15:00:00Z"},
            {"type": "plan_evaluated", "is_fixture": False, "proof_verified": True, "race_id": "HOT01", "spec_version": 1, "case_id": "HOT01-2", "work_cost": 50, "owner_id": "u3", "recorded_at": "2027-01-02T01:00:00Z"},
            # Fixture event MUST be ignored
            {"type": "plan_evaluated", "is_fixture": True, "proof_verified": True, "race_id": "QUIET01", "spec_version": 1, "case_id": "QUIET01-1", "work_cost": 10, "owner_id": "demo", "recorded_at": "2027-01-02T02:00:00Z"},
        ]
        syn_scores = compute_velocity_replenishment_scores(
            open_races=syn_open,
            ledger_events=syn_ledger,
            now_utc="2027-01-02T12:00:00Z",
            target_reserve_per_family=6,
        )
        self.assertEqual(syn_scores["families"][0]["checker_family"], "HotFamily")
        hot = syn_scores["families"][0]
        quiet = syn_scores["families"][1]
        self.assertEqual(hot["remaining_productive_search_opportunities"], 1)
        self.assertEqual(hot["contributor_activity"]["distinct_active_contributors"], 3)
        self.assertEqual(hot["first_record_velocity"]["first_records_in_window"], 2)
        self.assertGreater(hot["recent_improvement_magnitude"]["mean_relative_reduction"], 0.3)
        self.assertGreater(hot["rolling_reserve_target"], quiet["rolling_reserve_target"])
        self.assertGreater(hot["recommended_stage_races"], 0)
        self.assertEqual(quiet["contributor_activity"]["distinct_active_contributors"], 0)
        self.assertEqual(quiet["recommended_stage_races"], 0)

    def test_live_lean_4_14_0_replay_representative_and_negative(self) -> None:
        if not _has_lean() and os.environ.get("RTZ_REQUIRE_LEAN") != "1":
            self.skipTest("Lean 4.14.0 not installed in pure-Python test job.")
        elan_bin = str(Path.home() / ".elan" / "bin")
        if elan_bin not in os.environ.get("PATH", ""):
            os.environ["PATH"] = f"{elan_bin}:{os.environ.get('PATH', '')}"

        # One representative live Lean 4.14.0 reference + negative replay per activated race (9 positive + 9 negative)
        for rid in sorted(set(NEW_V2_SUCCESSORS) | set(NEW_V1_ACTIVATED)):
            entry = self.by_id[rid]
            pkg_dir = REPO_ROOT / entry["package_path"]
            c0 = entry["cases"][0]
            cid = c0["case_id"]
            with self.subTest(race=rid, case=cid):
                ref_bytes = (pkg_dir / "examples" / f"reference_{cid}.sbean").read_bytes()
                rec = replay.verify_sbean_bytes(ref_bytes, open_races_path=OPEN_RACES_PATH)
                self.assertTrue(rec.get("accepted"), f"{cid} rejected by Lean: {rec}")
                self.assertEqual(rec.get("cost"), int(c0["reference_cost"]))
                self.assertTrue(set(rec.get("axioms") or []).issubset(ALLOWED_AXIOMS), rec.get("axioms"))

                inv_bytes = (pkg_dir / "tests" / "invalid_case1.sbean").read_bytes()
                irec = replay.verify_sbean_bytes(inv_bytes, open_races_path=OPEN_RACES_PATH)
                self.assertFalse(irec.get("accepted"), f"{rid} negative fixture unexpectedly accepted by Lean")


if __name__ == "__main__":
    unittest.main()
