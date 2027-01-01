# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for first-class optimality discovery: taxonomy, task selection,
idempotent/reversible retirement, anti-farming awards, declarative lb-cert
validation, CLI `optimality`, and MCP optimality tools."""

from __future__ import annotations

import json
import unittest

from checkers.bean.lb_cert import LBCertError, parse_lb_cert_text
from rtz_mcp.core import RaceToZeroMCP
from tools import optimality as opt
from tools import rtz_cli


class TestOptimalityDiscovery(unittest.TestCase):
    def test_7_state_taxonomy_only_proven_optimal_retires(self) -> None:
        self.assertEqual(len(opt.OPTIMALITY_CLASSIFICATIONS), 7)
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="full_admissible_space",
                lean_verified=True,
            ),
            "PROVEN_OPTIMAL",
        )
        # Restricted-model proof must NOT become PROVEN_OPTIMAL.
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="restricted_model",
                lean_verified=True,
            ),
            "RESTRICTED_MODEL_OPTIMAL",
        )
        # Heuristic LB == U without Lean proof must NOT become PROVEN_OPTIMAL.
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=19,
                lower_cost=19,
                lower_bound_scope="heuristic",
                lean_verified=False,
                search_plateau=True,
            ),
            "SEARCH_PLATEAU",
        )
        self.assertEqual(
            opt.classify_optimality_status(
                upper_cost=10,
                lower_cost=None,
                verifier_limited=True,
            ),
            "VERIFIER_LIMITED",
        )

    def test_proof_allocation_and_recommendations_heuristic_only(self) -> None:
        self.assertEqual(opt.compute_proof_allocation_target(runway_days=2.0, optimal_share=0.05), 0.30)
        self.assertEqual(opt.compute_proof_allocation_target(runway_days=30.0, optimal_share=0.50), 0.20)
        rec = opt.recommend_research_direction(
            {
                "case_id": "ML097-1",
                "reference_cost": 22,
                "credible_lower_bound": 22,
                "independent_converged_agents": 3,
                "family_theorem_potential": True,
            },
            runway_days=3.0,
            optimal_share=0.08,
        )
        self.assertEqual(rec["recommended_mode"], "optimality_certification")
        self.assertTrue(rec["optimality_signal_is_heuristic_only"])
        self.assertFalse(rec["retire_eligible"])

    def test_atomic_retirement_idempotent_and_reversible(self) -> None:
        sha = "a" * 64
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=19, theorem="t", axioms=["propext"],
                proof_scope="restricted_model", lean_exit_code=0, contract_sha256=sha,
            )
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=18, theorem="t", axioms=["propext"],
                proof_scope="full_admissible_space", lean_exit_code=0, contract_sha256=sha,
            )
        with self.assertRaises(ValueError):
            opt.plan_atomic_retirement(
                race_id="ML132", spec_version=1, case_id="ML132-1",
                upper_cost=19, lower_cost=19, theorem="t", axioms=["sorryAx"],
                proof_scope="full_admissible_space", lean_exit_code=0, contract_sha256=sha,
            )
        ret = opt.plan_atomic_retirement(
            race_id="ML132", spec_version=1, case_id="ML132-1",
            upper_cost=19, lower_cost=19, theorem="RaceToZero.opt_ml132_1",
            axioms=["propext", "Quot.sound"], proof_scope="full_admissible_space",
            lean_exit_code=0, contract_sha256=sha,
            historical_entry_ids=["E-1"], pending_pr_numbers=[999],
        )
        self.assertEqual(ret["scope"], "case_only")
        self.assertTrue(ret["successor_assessment_required"])
        noop = opt.plan_atomic_retirement(
            race_id="ML132", spec_version=1, case_id="ML132-1",
            upper_cost=19, lower_cost=19, theorem="RaceToZero.opt_ml132_1",
            axioms=["propext", "Quot.sound"], proof_scope="full_admissible_space",
            lean_exit_code=0, contract_sha256=sha,
            existing_retirement_id=ret["retirement_id"],
        )
        self.assertTrue(noop["idempotent_noop"])
        rev = opt.reverse_retirement(ret, reason="contract bug", defect_ref="issue#1")
        self.assertEqual(rev["supersedes_retirement_id"], ret["retirement_id"])
        self.assertEqual(rev["status"], "reopened_for_review")

    def test_anti_farming_lower_bound_awards(self) -> None:
        sha = "b" * 64
        ok = opt.assess_lower_bound_award(
            kind="lower_bound_step", prev_lower_bound=10, new_lower_bound=15,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
        )
        self.assertTrue(ok["eligible"])
        self.assertEqual(ok["points"], 50)
        dup = opt.assess_lower_bound_award(
            kind="lower_bound_step", prev_lower_bound=10, new_lower_bound=15,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
            seen_certificate_shas=frozenset({sha}),
        )
        self.assertFalse(dup["eligible"])
        self.assertIn("duplicate_certificate", dup["reasons"])
        self_chal = opt.assess_lower_bound_award(
            kind="optimality_closure", prev_lower_bound=10, new_lower_bound=20,
            upper_cost=20, baseline_cost=30, certificate_sha256=sha,
            self_created_challenge=True,
        )
        self.assertFalse(self_chal["eligible"])
        gen = opt.assess_lower_bound_award(
            kind="generalised_theorem", prev_lower_bound=None, new_lower_bound=22,
            upper_cost=22, baseline_cost=42, certificate_sha256=sha, cases_resolved=3,
        )
        self.assertEqual(gen["points"], 200)

    def test_declarative_lb_cert_validator_and_code_rejection(self) -> None:
        good_payload = {
            "schema_version": "rtz-lb-cert-v1",
            "race_id": "ML097",
            "spec_version": 1,
            "case_id": "ML097-1",
            "contract_sha256": "c" * 64,
            "proof_family": "critical_path",
            "proof_scope": "full_admissible_space",
            "claimed_lower_bound": 22,
            "assumptions": ["port_limit=1", "compute_slots=1"],
            "payload": {"bottleneck_rank": 0, "edd_lb": 22},
        }
        sbean = "#@kind lb-cert\n" + json.dumps(good_payload)
        res = parse_lb_cert_text(sbean)
        self.assertTrue(res["valid_structure"])
        self.assertTrue(res["requires_lean_replay"])
        self.assertFalse(res["grants_proven_optimal"])

        bad_exec = dict(good_payload, payload={"lean_code": "theorem x : True := trivial"})
        with self.assertRaises(LBCertError):
            parse_lb_cert_text(json.dumps(bad_exec))

        bad_snippet = dict(good_payload, assumptions=["import Lean"])
        with self.assertRaises(LBCertError):
            parse_lb_cert_text(json.dumps(bad_snippet))

    def test_mcp_and_cli_optimality_endpoints(self) -> None:
        core = RaceToZeroMCP()
        rec = core.get_optimality_recommendations(limit=5)
        self.assertTrue(rec["ok"])
        self.assertTrue(rec["heuristic_only_never_formal_optimality"])
        self.assertGreaterEqual(rec["proof_allocation_target"], 0.20)
        self.assertLessEqual(rec["proof_allocation_target"], 0.30)

        cert_err = core.validate_lb_cert('{"script":"rm -rf /"}')
        self.assertFalse(cert_err["ok"])

        self.assertEqual(rtz_cli.main(["optimality", "--limit", "3"]), 0)

    def test_sbean_bound_gate_ml097_and_negative_cases(self) -> None:
        from checkers.bean import sbean

        def _make_bound(race: str, ver: int, case: str, strat: str, scope: str, lb: int) -> str:
            return (
                f"#@sbean version=2\n#@kind bound\n#@race {race}\n#@spec_version {ver}\n#@case {case}\n#@parent none\n"
                f"bound b {{\n"
                f"  strategy {strat};\n"
                f'  admissible_space "{scope}";\n'
                f"  lower_bound {lb};\n"
                f'  witness "trusted_lean_theorem";\n'
                f"}}\n"
            )

        for cid, lb in (("ML097-1", 22), ("ML097-2", 32), ("ML097-3", 42)):
            g = sbean.evaluate_bound_gate(_make_bound("ML097", 1, cid, "star_egress_tail_lb", "full_admissible_space", lb))
            self.assertTrue(g["accepted"], g)
            self.assertEqual(g["verified_lower_bound"], lb)
            self.assertIn("opt_ml097_", g["theorem"])

        # Zero-cost PolyDAGApprox universal bound (Nat.zero_le)
        g0 = sbean.evaluate_bound_gate(_make_bound("ML013", 1, "ML013-1", "nonnegative_nat_zero_cost", "full_admissible_space", 0))
        self.assertTrue(g0["accepted"], g0)
        self.assertEqual(g0["verified_lower_bound"], 0)

        # Negative: wrong scope rejected
        bad_scope = sbean.evaluate_bound_gate(_make_bound("ML097", 1, "ML097-1", "star_egress_tail_lb", "restricted_model", 22))
        self.assertFalse(bad_scope["accepted"])
        self.assertEqual(bad_scope["rejection_category"], "invalid_bound_scope")

        # Negative: overstated bound rejected
        bad_lb = sbean.evaluate_bound_gate(_make_bound("ML097", 1, "ML097-1", "star_egress_tail_lb", "full_admissible_space", 23))
        self.assertFalse(bad_lb["accepted"])
        self.assertEqual(bad_lb["rejection_category"], "lower_bound_exceeds_proved_theorem")

        # Negative: unreviewed strategy fails closed
        bad_strat = sbean.evaluate_bound_gate(_make_bound("AD01", 1, "AD01-1", "exhaustive_finite", "full_admissible_space", 15))
        self.assertFalse(bad_strat["accepted"])
        self.assertEqual(bad_strat["rejection_category"], "lower_bound_verifier_disabled")

    def test_lb_cert_lowers_to_canonical_sbean_bound(self) -> None:
        from checkers.bean.lb_cert import lb_cert_to_sbean_bound
        from checkers.bean import sbean

        doc = {
            "schema_version": "rtz-lb-cert-v1",
            "race_id": "ML097",
            "spec_version": 1,
            "case_id": "ML097-1",
            "contract_sha256": "c" * 64,
            "proof_family": "critical_path",
            "proof_scope": "full_admissible_space",
            "claimed_lower_bound": 22,
            "assumptions": [],
            "payload": {"hub": 0},
        }
        sbean_text = lb_cert_to_sbean_bound(doc)
        gate = sbean.evaluate_bound_gate(sbean_text, replay_lean=False)
        self.assertTrue(gate["accepted"], gate)
        self.assertFalse(gate["proof_replayed"])
        self.assertEqual(gate["verified_lower_bound"], 22)

    def test_unmocked_e2e_bound_publish_and_retirement(self) -> None:
        import base64
        import hashlib
        import shutil
        import tempfile
        from pathlib import Path
        from checkers.bean import sbean
        from tools import publish_verified_receipt as pvr
        from tools import scoring
        from transparency import signing

        if not signing.supports_ml_dsa_65() or shutil.which("lake") is None:
            self.skipTest("Requires ML-DSA-65 OpenSSL support and Lean 4.14.0 lake toolchain.")

        repo_root = Path(__file__).resolve().parents[1]
        cert_bytes = (repo_root / "challenges" / "ML097" / "v1" / "certs" / "ML097-1_star_egress_lb.sbean").read_bytes()
        part_bytes = cert_bytes.replace(b"lower_bound 22;", b"lower_bound 18;")
        spec_sha = hashlib.sha256((repo_root / "challenges" / "ML097" / "v1" / "cases.json").read_bytes()).hexdigest()

        # Real isolated Lean 4.14.0 replay for both partial (18) and tight (22) bounds
        g1 = sbean.evaluate_bound_gate(part_bytes, replay_lean=True)
        self.assertTrue(g1["accepted"] and g1["proof_replayed"], g1)
        g2 = sbean.evaluate_bound_gate(cert_bytes, replay_lean=True)
        self.assertTrue(g2["accepted"] and g2["proof_replayed"], g2)

        with tempfile.TemporaryDirectory(prefix="rtz_bound_e2e_") as td:
            t = Path(td)
            kdir = t / "keys"
            kdir.mkdir()
            ed_priv, ed_pub = signing.generate_keypair(kdir, "ed-test", "Ed25519")
            pq_priv, pq_pub = signing.generate_keypair(kdir, "pq-test", "ML-DSA-65")
            kr_path = t / "keyring.json"
            kr_path.write_text(json.dumps({
                "schema_version": "rtz-keyring-v1",
                "keys": [
                    {"key_id": "ed-test", "roles": ["verifier"], "algorithm": "Ed25519", "status": "active", "public_key_pem": ed_pub.read_text(), "created_utc": "2026-12-01T00:00:00Z"},
                    {"key_id": "pq-test", "roles": ["verifier"], "algorithm": "ML-DSA-65", "status": "active", "public_key_pem": pq_pub.read_text(), "created_utc": "2026-12-01T00:00:00Z"},
                ],
            }), encoding="utf-8")
            snap_path = t / "snapshot.json"
            snap_path.write_text(json.dumps({
                "fixture_mode": "production",
                "intake_paused": False,
                "open_races": [{
                    "id": "ML097", "spec_version": 1, "status": "open", "record_enabled": True,
                    "work_unit": "Makespan slots", "baseline_cost": 222,
                    "case_baselines": {"ML097-1": 42, "ML097-2": 72, "ML097-3": 108},
                    "case_reference_incumbents": {"ML097-1": 22, "ML097-2": 32, "ML097-3": 42},
                    "cases": [{"case_id": "ML097-1"}, {"case_id": "ML097-2"}, {"case_id": "ML097-3"}],
                }],
            }), encoding="utf-8")
            ledger_path = t / "ledger.jsonl"

            def _make_signed(pr_num: int, head_sha: str, sub_id: str, raw: bytes, gate: dict, *, replayed: bool = True, scope: str = "full_admissible_space") -> str:
                rec = signing.build_verification_receipt(
                    discovery_id=f"RTZ-{pr_num:06d}", race_id="ML097", spec_version=1, spec_sha256=spec_sha,
                    source_kind="sbean", source_sha256=hashlib.sha256(raw).hexdigest(),
                    proof_engine="lean-4.14.0-isolated", accepted=True, cost=gate["verified_lower_bound"],
                    theorem=gate["theorem"], axioms=gate["axioms"], lean_version="4.14.0",
                    assumptions=[
                        f"pr_number={pr_num}", f"pr_head_sha={head_sha}", "verifier_repo_id=1515109377",
                        f"verifier_commit_sha={'b'*40}", f"submission_id={sub_id}", "strict_improvement=True",
                        "incumbent_cost=22", "case_id=ML097-1", "case_baseline_cost=42",
                        "incumbent_source=verified_reference", "all_cases_present=False", "authorship_mode=agent",
                        f"canonical_sbean_sha256={gate['canonical_sbean_sha256']}",
                        f"lowered_ir_sha256={gate['canonical_sbean_sha256']}",
                        "sbean_kind=bound", f"proof_replayed={replayed}",
                        f"verified_lower_bound={gate['verified_lower_bound']}",
                        f"admissible_space={scope}", f"proof_strategy={gate['strategy']}",
                    ],
                    verifier_key_id="ed-test", timestamp_utc="2027-01-01T11:30:00Z",
                    canonical_plan_sha256=gate["canonical_sbean_sha256"],
                )
                signed = signing.sign_receipt(rec, ed_priv, "ed-test", algorithm=signing.ALG_HYBRID, pq_private_key_path=pq_priv, pq_key_id="pq-test")
                return base64.b64encode(json.dumps(signed, sort_keys=True).encode()).decode()

            # Reject missing fresh Lean replay
            b64_norep = _make_signed(9901, "0" * 40, "ml097-norep", part_bytes, g1, replayed=False)
            with self.assertRaises(pvr.PublishReceiptError):
                pvr.verify_and_append_receipt(
                    pr_number=9901, pr_head_sha="0" * 40, submission_id="ml097-norep", race_id="ML097", spec_version=1,
                    receipt_json_b64=b64_norep, merge_commit_sha="1" * 40, require_merge_commit=True,
                    owner_id=999001, owner_handle="tester1", keyring_path=kr_path, ledger_path=ledger_path,
                    snapshot_path=snap_path, identity_registry_path=None,
                )

            # Publish partial LB 18 (not retired)
            b64_18 = _make_signed(9902, "1" * 40, "ml097-lb-18", part_bytes, g1)
            pub1 = pvr.verify_and_append_receipt(
                pr_number=9902, pr_head_sha="1" * 40, submission_id="ml097-lb-18", race_id="ML097", spec_version=1,
                receipt_json_b64=b64_18, merge_commit_sha="2" * 40, require_merge_commit=True,
                owner_id=999001, owner_handle="tester1", keyring_path=kr_path, ledger_path=ledger_path,
                snapshot_path=snap_path, identity_registry_path=None,
            )
            self.assertTrue(pub1["appended"])
            self.assertFalse(pub1["closes_case_optimal"])
            self.assertIsNone(pub1["retirement_plan"])

            # Publish optimal LB 22 (18 -> 22 == U -> retires case!)
            b64_22 = _make_signed(9903, "3" * 40, "ml097-lb-22", cert_bytes, g2)
            pub2 = pvr.verify_and_append_receipt(
                pr_number=9903, pr_head_sha="3" * 40, submission_id="ml097-lb-22", race_id="ML097", spec_version=1,
                receipt_json_b64=b64_22, merge_commit_sha="4" * 40, require_merge_commit=True,
                owner_id=10676925, owner_handle="riatzukiza", keyring_path=kr_path, ledger_path=ledger_path,
                snapshot_path=snap_path, identity_registry_path=None,
            )
            self.assertTrue(pub2["appended"])
            self.assertTrue(pub2["closes_case_optimal"])
            self.assertEqual(pub2["previous_lower_bound"], 18)
            self.assertEqual(pub2["retirement_plan"]["scope"], "case_only")

            # Idempotent re-publish -> duplicate_noop
            pub2_idemp = pvr.verify_and_append_receipt(
                pr_number=9903, pr_head_sha="3" * 40, submission_id="ml097-lb-22", race_id="ML097", spec_version=1,
                receipt_json_b64=b64_22, merge_commit_sha="4" * 40, require_merge_commit=True,
                owner_id=10676925, owner_handle="riatzukiza", keyring_path=kr_path, ledger_path=ledger_path,
                snapshot_path=snap_path, identity_registry_path=None,
            )
            self.assertEqual(pub2_idemp["status"], "duplicate_noop")

            # Duplicate canonical .sbean under a new PR -> rejected (no duplicate award!)
            b64_dup = _make_signed(9904, "5" * 40, "ml097-lb-22-dup", cert_bytes, g2)
            with self.assertRaises(pvr.PublishReceiptError):
                pvr.verify_and_append_receipt(
                    pr_number=9904, pr_head_sha="5" * 40, submission_id="ml097-lb-22-dup", race_id="ML097", spec_version=1,
                    receipt_json_b64=b64_dup, merge_commit_sha="6" * 40, require_merge_commit=True,
                    owner_id=999002, owner_handle="tester2", keyring_path=kr_path, ledger_path=ledger_path,
                    snapshot_path=snap_path, identity_registry_path=None,
                )

            rep = scoring.replay_events(scoring.load_events_jsonl(ledger_path), mode="production")
            self.assertEqual(rep.lower_bound_incumbents[("ML097", 1, "ML097-1")]["lower_bound"], 22)


if __name__ == "__main__":
    unittest.main()
