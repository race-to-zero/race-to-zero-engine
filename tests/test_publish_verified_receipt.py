# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/publish_verified_receipt.py (H-07 + per-case Stage 2 scoring).

Exercises real OpenSSL >= 3.5 hybrid-ed25519-ml-dsa-65 signing & verification
via `transparency.signing.verify_receipt_signature()` using ephemeral test keys,
plus non-PQ workflow and agent.txt ASCII audits that run on every runner.
"""

from __future__ import annotations

import base64
import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools.export_snapshot import build_production_snapshot
from tools.publish_verified_receipt import PublishReceiptError, verify_and_append_receipt
from tools.reconcile_submission import ReconcileError, reconcile_submission
from tools.scoring import assert_replay_invariants, load_events_jsonl, replay_events
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    build_verification_receipt,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
    sign_receipt,
    supports_ml_dsa_65,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _b64(obj: dict) -> str:
    return base64.b64encode(json.dumps(obj, sort_keys=True).encode("utf-8")).decode("ascii")


@unittest.skipUnless(supports_ml_dsa_65(), "OpenSSL >= 3.5 required for hybrid ML-DSA-65 tests")
class TestPublishVerifiedReceipt(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory(prefix="rtz_pub_rcpt_")
        self.tmp = Path(self._td.name)
        self.ed_priv, self.ed_pub = generate_ed25519_keypair(self.tmp, "ed-test-1")
        self.pq_priv, self.pq_pub = generate_ml_dsa_65_keypair(self.tmp, "pq-test-1")
        self.keyring = {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": "ed-test-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["verifier"],
                    "public_key_pem": self.ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                },
                {
                    "key_id": "pq-test-1",
                    "algorithm": ALG_ML_DSA_65,
                    "roles": ["verifier"],
                    "public_key_pem": self.pq_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                },
            ],
        }
        self.keyring_path = self.tmp / "keyring.json"
        self.keyring_path.write_text(json.dumps(self.keyring, indent=2), encoding="utf-8")
        self.ledger_path = self.tmp / "ledger.jsonl"
        self.snapshot_path = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
        self.head_sha = "a" * 40

    def tearDown(self) -> None:
        self._td.cleanup()

    def _make_signed(
        self,
        *,
        pr_number: int = 12,
        head_sha: str | None = None,
        race_id: str = "N03",
        spec_version: int = 2,
        case_id: str | None = "N03-1",
        cost: int = 27,
        incumbent_cost: int = 28,
        accepted: bool = True,
        strict_imp: bool = True,
        authorship_mode: str | None = "ai_assisted",
        submission_id: str | None = None,
        source_kind: str = "sbean",
        canonical_sbean_sha256: str | None = "4" * 64,
        lowered_ir_sha256: str | None = "5" * 64,
        verifier_repo_id: str | None = "1515109377",
        verifier_commit_sha: str | None = None,
        alg: str = ALG_HYBRID,
        theorem: str | None = None,
        ts: str = "2026-12-29T00:10:00Z",
    ) -> dict:
        eff_head = head_sha or self.head_sha
        eff_thm = theorem or (
            "RaceToZero.O02TopK.checkO02Case_sound"
            if race_id == "O02"
            else "RaceToZero.N03Competitive.checkCase_sound"
        )
        assumptions = [
            f"pr_number={pr_number}",
            f"pr_head_sha={eff_head}",
            f"verifier_commit_sha={verifier_commit_sha or ('b' * 40)}",
            f"strict_improvement={strict_imp}",
            f"incumbent_cost={incumbent_cost}",
        ]
        if verifier_repo_id is not None:
            assumptions.append(f"verifier_repo_id={verifier_repo_id}")
        if canonical_sbean_sha256 is not None:
            assumptions.append(f"canonical_sbean_sha256={canonical_sbean_sha256}")
        if lowered_ir_sha256 is not None:
            assumptions.append(f"lowered_ir_sha256={lowered_ir_sha256}")
        if case_id is not None:
            assumptions.append(f"case_id={case_id}")
        if authorship_mode is not None:
            assumptions.append(f"authorship_mode={authorship_mode}")
        if submission_id is not None:
            assumptions.append(f"submission_id={submission_id}")
        rcpt = build_verification_receipt(
            discovery_id=f"RTZ-{pr_number:06d}",
            race_id=race_id,
            spec_version=spec_version,
            spec_sha256="1" * 64,
            source_kind=source_kind,
            source_sha256="2" * 64,
            proof_engine="lean-4.14.0",
            accepted=accepted,
            cost=cost,
            theorem=eff_thm,
            axioms=["Classical.choice", "Quot.sound", "propext"],
            lean_version="Lean 4.14.0",
            assumptions=assumptions,
            verifier_key_id="ed-test-1",
            timestamp_utc=ts,
            canonical_plan_sha256="3" * 64,
        )
        if alg == ALG_HYBRID:
            return sign_receipt(
                rcpt,
                self.ed_priv,
                "ed-test-1",
                algorithm=ALG_HYBRID,
                pq_private_key_path=self.pq_priv,
                pq_key_id="pq-test-1",
            )
        return sign_receipt(rcpt, self.ed_priv, "ed-test-1", algorithm=ALG_ED25519)

    def test_real_pr1_and_pr2_reference_floor_ties_rejected(self) -> None:
        pr1_head = "0642beecc6b44194a82e8f4576ee49abdda78f86"
        s_pr1 = self._make_signed(
            pr_number=1,
            head_sha=pr1_head,
            race_id="O02",
            spec_version=1,
            case_id="O02-1",
            cost=35,
            incumbent_cost=35,
            strict_imp=False,
            authorship_mode="ai_assisted",
        )
        with self.assertRaisesRegex(PublishReceiptError, "strict_improvement"):
            verify_and_append_receipt(
                pr_number=1,
                pr_head_sha=pr1_head,
                submission_id="o02-v1-case1-opt-35",
                race_id="O02",
                spec_version=1,
                receipt_json_b64=_b64(s_pr1),
                owner_id=100001,
                owner_handle="contrib-pr1",
                keyring_path=self.keyring_path,
                ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )

        # Even if a buggy caller asserted strict_improvement=True at the reference floor,
        # publish_verified_receipt must independently reject 35 >= 35 and 102 >= 102!
        s_pr1_forced = self._make_signed(
            pr_number=1,
            head_sha=pr1_head,
            race_id="O02",
            spec_version=1,
            case_id="O02-1",
            cost=35,
            incumbent_cost=663,
            strict_imp=True,
            authorship_mode="ai_assisted",
        )
        with self.assertRaisesRegex(PublishReceiptError, "No strict improvement.*35.*35"):
            verify_and_append_receipt(
                pr_number=1,
                pr_head_sha=pr1_head,
                submission_id="o02-v1-case1-opt-35",
                race_id="O02",
                spec_version=1,
                receipt_json_b64=_b64(s_pr1_forced),
                owner_id=100001,
                owner_handle="contrib-pr1",
                keyring_path=self.keyring_path,
                ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )

        pr2_head = "ce2d0f2db93e6f1c2b63c194d9a9b4777fcde994"
        s_pr2_forced = self._make_signed(
            pr_number=2,
            head_sha=pr2_head,
            race_id="O02",
            spec_version=1,
            case_id="O02-2",
            cost=102,
            incumbent_cost=663,
            strict_imp=True,
            authorship_mode="ai_assisted",
        )
        with self.assertRaisesRegex(PublishReceiptError, "No strict improvement.*102.*102"):
            verify_and_append_receipt(
                pr_number=2,
                pr_head_sha=pr2_head,
                submission_id="o02-v1-case2-opt-102",
                race_id="O02",
                spec_version=1,
                receipt_json_b64=_b64(s_pr2_forced),
                owner_id=100002,
                owner_handle="contrib-pr2",
                keyring_path=self.keyring_path,
                ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )
        self.assertFalse(self.ledger_path.exists())

    def test_independent_per_case_strict_improvements_and_snapshot_projection(self) -> None:
        h1, h2, h3 = "1" * 40, "2" * 40, "3" * 40
        m1 = "9" * 40
        s_o1 = self._make_signed(
            pr_number=10, head_sha=h1, race_id="O02", spec_version=1,
            case_id="O02-1", cost=34, incumbent_cost=35, authorship_mode="ai_assisted",
            submission_id="o02-v1-c1-34", ts="2026-12-29T00:10:00Z",
        )
        # require_merge_commit=True fails closed without 40-char merge_commit_sha.
        with self.assertRaisesRegex(PublishReceiptError, "merge_commit_sha"):
            verify_and_append_receipt(
                pr_number=10, pr_head_sha=h1, submission_id="o02-v1-c1-34",
                race_id="O02", spec_version=1, receipt_json_b64=_b64(s_o1),
                require_merge_commit=True,
                owner_id=100001, owner_handle="alice",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )
        r1 = verify_and_append_receipt(
            pr_number=10, pr_head_sha=h1, submission_id="o02-v1-c1-34",
            race_id="O02", spec_version=1, receipt_json_b64=_b64(s_o1),
            merge_commit_sha=m1, require_merge_commit=True,
            owner_id=100001, owner_handle="alice",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertTrue(r1["appended"])
        self.assertEqual(r1["merge_commit_sha"], m1)
        self.assertEqual(r1["case_id"], "O02-1")
        self.assertEqual(r1["case_baseline_cost"], 42)
        self.assertEqual(r1["incumbent_before"], 35)
        self.assertFalse(r1["all_cases_present"])
        self.assertEqual(r1["authorship_mode"], "ai_assisted")

        # Duplicate replay is an idempotent no-op returning full reconciliation fields.
        r_dup = verify_and_append_receipt(
            pr_number=10, pr_head_sha=h1, submission_id="o02-v1-c1-34",
            race_id="O02", spec_version=1, receipt_json_b64=_b64(s_o1),
            merge_commit_sha=m1, require_merge_commit=True,
            owner_id=100001, owner_handle="alice",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertFalse(r_dup["appended"])
        self.assertEqual(r_dup["status"], "duplicate_noop")
        self.assertEqual(r_dup["discovery_id"], "RTZ-000010")
        self.assertEqual(r_dup["entry_id"], "E-O02-v1-PR10")
        self.assertEqual(r_dup["merge_commit_sha"], m1)

        # Conflicting merge_commit_sha on duplicate replay fails closed.
        with self.assertRaisesRegex(PublishReceiptError, "Conflicting merge_commit_sha"):
            verify_and_append_receipt(
                pr_number=10, pr_head_sha=h1, submission_id="o02-v1-c1-34",
                race_id="O02", spec_version=1, receipt_json_b64=_b64(s_o1),
                merge_commit_sha="8" * 40, require_merge_commit=True,
                owner_id=100001, owner_handle="alice",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )

        # Independent case O02-2=101 must succeed without colliding with O02-1=34.
        s_o2 = self._make_signed(
            pr_number=11, head_sha=h2, race_id="O02", spec_version=1,
            case_id="O02-2", cost=101, incumbent_cost=102, authorship_mode="ai_assisted",
            submission_id="o02-v1-c2-101", ts="2026-12-29T00:11:00Z",
        )
        r2 = verify_and_append_receipt(
            pr_number=11, pr_head_sha=h2, submission_id="o02-v1-c2-101",
            race_id="O02", spec_version=1, receipt_json_b64=_b64(s_o2),
            owner_id=100002, owner_handle="bob",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertTrue(r2["appended"])
        self.assertEqual(r2["case_baseline_cost"], 145)
        self.assertEqual(r2["incumbent_before"], 102)
        self.assertIsNone(r2["parent_id"])

        # Independent race N03-1=27 (< 28 ref floor).
        s_n1 = self._make_signed(
            pr_number=12, head_sha=h3, race_id="N03", spec_version=2,
            case_id="N03-1", cost=27, incumbent_cost=28, authorship_mode="ai_assisted",
            submission_id="n03-v2-c1-27", ts="2026-12-29T00:12:00Z",
        )
        r3 = verify_and_append_receipt(
            pr_number=12, pr_head_sha=h3, submission_id="n03-v2-c1-27",
            race_id="N03", spec_version=2, receipt_json_b64=_b64(s_n1),
            owner_id=100003, owner_handle="carol",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertTrue(r3["appended"])
        self.assertEqual(r3["case_baseline_cost"], 72)

        evs = load_events_jsonl(self.ledger_path)
        rep = replay_events(evs, mode="production")
        assert_replay_invariants(rep)
        self.assertEqual(rep.aggregate_incumbents[("O02", 1)]["aggregate_cost"], 427)
        self.assertEqual(rep.aggregate_incumbents[("N03", 2)]["aggregate_cost"], 207)
        self.assertEqual(rep.incumbents, {})
        for c in rep.contributors:
            self.assertEqual(c["total_points"], 100)
        for e in rep.entries:
            self.assertFalse(e["all_cases_present"])
            self.assertEqual(e["authorship_mode"], "ai_assisted")

        # Snapshot export must reflect exact derived aggregates & per-case incumbents.
        snap = build_production_snapshot(ledger_path=self.ledger_path)
        o02 = next(r for r in snap["open_races"] if r["id"] == "O02")
        n03 = next(r for r in snap["open_races"] if r["id"] == "N03")
        self.assertEqual(o02["aggregate_incumbent_cost"], 427)
        self.assertEqual(o02["case_incumbents"]["O02-1"]["cost"], 34)
        self.assertEqual(o02["case_incumbents"]["O02-1"]["source"], "competitive_record")
        self.assertEqual(o02["case_incumbents"]["O02-2"]["cost"], 101)
        self.assertEqual(o02["case_incumbents"]["O02-2"]["source"], "competitive_record")
        self.assertEqual(o02["case_incumbents"]["O02-3"]["cost"], 292)
        self.assertEqual(o02["case_incumbents"]["O02-3"]["source"], "verified_reference")
        self.assertEqual(n03["aggregate_incumbent_cost"], 207)

        # Tied O02-1=34 (distinct canonical .sbean digest) must fail closed on strict improvement.
        s_tie = self._make_signed(
            pr_number=13, head_sha="4" * 40, race_id="O02", spec_version=1,
            case_id="O02-1", cost=34, incumbent_cost=34, authorship_mode="human",
            canonical_sbean_sha256="d" * 64,
        )
        with self.assertRaisesRegex(PublishReceiptError, "No strict improvement"):
            verify_and_append_receipt(
                pr_number=13, pr_head_sha="4" * 40, submission_id="o02-v1-c1-tie",
                race_id="O02", spec_version=1, receipt_json_b64=_b64(s_tie),
                owner_id=100004, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

    def test_rejects_tampered_wrong_alg_missing_fields_closed_race_and_mismatched_pr(self) -> None:
        s_ok = self._make_signed(pr_number=21, cost=27, submission_id="sub-21")

        # 1. Tampered cost after signing
        s_tamp = copy.deepcopy(s_ok)
        s_tamp["cost"] = 1
        with self.assertRaisesRegex(PublishReceiptError, "verification failed"):
            verify_and_append_receipt(
                pr_number=21, pr_head_sha=self.head_sha, submission_id="sub-21",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_tamp),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 2. Ed25519-only (must require hybrid-ed25519-ml-dsa-65!)
        s_ed = self._make_signed(pr_number=22, cost=27, alg=ALG_ED25519)
        with self.assertRaisesRegex(PublishReceiptError, "hybrid-ed25519-ml-dsa-65"):
            verify_and_append_receipt(
                pr_number=22, pr_head_sha=self.head_sha, submission_id="sub-22",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ed),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 3. Missing authorship_mode
        s_no_mode = self._make_signed(pr_number=24, cost=27, authorship_mode=None)
        with self.assertRaisesRegex(PublishReceiptError, "authorship_mode"):
            verify_and_append_receipt(
                pr_number=24, pr_head_sha=self.head_sha, submission_id="sub-24",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_no_mode),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 4. Missing case_id on multi-case race
        s_no_case = self._make_signed(pr_number=25, cost=27, case_id=None)
        with self.assertRaisesRegex(PublishReceiptError, "case_id"):
            verify_and_append_receipt(
                pr_number=25, pr_head_sha=self.head_sha, submission_id="sub-25",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_no_case),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 5. accepted=False
        s_rej = self._make_signed(pr_number=26, cost=27, accepted=False)
        with self.assertRaisesRegex(PublishReceiptError, "accepted"):
            verify_and_append_receipt(
                pr_number=26, pr_head_sha=self.head_sha, submission_id="sub-26",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_rej),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 6. submission_id assumption mismatch
        with self.assertRaisesRegex(PublishReceiptError, "submission_id"):
            verify_and_append_receipt(
                pr_number=21, pr_head_sha=self.head_sha, submission_id="sub-other",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ok),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 7. Closed / gm-held M03
        s_m03 = self._make_signed(pr_number=23, race_id="M03", spec_version=1, cost=48)
        with self.assertRaisesRegex(PublishReceiptError, "not cleared"):
            verify_and_append_receipt(
                pr_number=23, pr_head_sha=self.head_sha, submission_id="sub-23",
                race_id="M03", spec_version=1, receipt_json_b64=_b64(s_m03),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 8. Mismatched PR number / head SHA
        with self.assertRaisesRegex(PublishReceiptError, "discovery_id|pr_number"):
            verify_and_append_receipt(
                pr_number=99, pr_head_sha=self.head_sha, submission_id="sub-99",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ok),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )
        with self.assertRaisesRegex(PublishReceiptError, "pr_head_sha"):
            verify_and_append_receipt(
                pr_number=21, pr_head_sha="f" * 40, submission_id="sub-21",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ok),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 10. Reject json_plan source_kind, wrong verifier_repo_id, missing sbean/IR digests
        s_json = self._make_signed(pr_number=27, cost=27, source_kind="json_plan")
        with self.assertRaisesRegex(PublishReceiptError, "source_kind='sbean'"):
            verify_and_append_receipt(
                pr_number=27, pr_head_sha=self.head_sha, submission_id="sub-27",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_json),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )
        s_bad_repo = self._make_signed(pr_number=28, cost=27, verifier_repo_id="1515721584")
        with self.assertRaisesRegex(PublishReceiptError, "verifier_repo_id"):
            verify_and_append_receipt(
                pr_number=28, pr_head_sha=self.head_sha, submission_id="sub-28",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_bad_repo),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )
        s_no_sbean_sha = self._make_signed(pr_number=29, cost=27, canonical_sbean_sha256=None)
        with self.assertRaisesRegex(PublishReceiptError, "canonical_sbean_sha256"):
            verify_and_append_receipt(
                pr_number=29, pr_head_sha=self.head_sha, submission_id="sub-29",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_no_sbean_sha),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )
        s_no_ir_sha = self._make_signed(pr_number=30, cost=27, lowered_ir_sha256=None)
        with self.assertRaisesRegex(PublishReceiptError, "lowered_ir_sha256"):
            verify_and_append_receipt(
                pr_number=30, pr_head_sha=self.head_sha, submission_id="sub-30",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_no_ir_sha),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 9. Missing owner_id (never fabricated!)
        with self.assertRaisesRegex(PublishReceiptError, "owner_id"):
            verify_and_append_receipt(
                pr_number=21, pr_head_sha=self.head_sha, submission_id="sub-21",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ok),
                owner_id=None, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )


class TestPublishWorkflowAndAgentBriefs(unittest.TestCase):
    def test_workflow_dispatch_inputs_openssl_pin_and_branch_safety(self) -> None:
        wf = (REPO_ROOT / ".github" / "workflows" / "publish-competition-data.yml").read_text(
            encoding="utf-8"
        )
        for key in (
            "pr_number:",
            "pr_head_sha:",
            "merge_commit_sha:",
            "submission_id:",
            "race_id:",
            "spec_version:",
            "receipt_json_b64:",
        ):
            self.assertIn(key, wf)
        self.assertIn("verify_and_append_receipt", wf)
        self.assertIn('pr_data.get("merged") is not True', wf)
        self.assertIn("require_merge_commit=True", wf)
        self.assertIn(
            "actions/create-github-app-token@acaece7d8da19e4b5d04e168913c70a76932682e", wf
        )
        self.assertNotIn("dispatch was skipped", wf)
        self.assertNotIn("receipt.get(\"payload\"", wf)
        self.assertNotIn("$CONDA", wf)
        self.assertNotIn("conda-forge", wf)
        self.assertIn("actions/cache@5a3ec84eff668545956fd18022155c47e93e2684", wf)
        self.assertIn(
            "809c73022dfbda5dc7c6c6908cb838d59cbbace61c02f4e6b5cbf0b3c456ca03", wf
        )
        self.assertIn("refs/heads/competition-data", wf)
        self.assertNotIn("git push origin HEAD:main", wf)
        self.assertIn("publish-competition-snapshot.yml/dispatches", wf)

    def test_reconcile_submission_rejects_unmerged_and_supports_idempotent_dispatch(self) -> None:
        calls: list[tuple[str, str, dict | None]] = []
        pr_state = {"merged": False, "merge_commit_sha": None}
        merge_sha = "7" * 40
        head_sha = "6" * 40
        data_sha = "5" * 40
        snap_sha = "4" * 64

        def transport(method: str, url: str, payload: dict | None, headers: dict) -> tuple[int, dict, object]:
            calls.append((method, url, payload))
            if method == "GET" and url.endswith("/repos/race-to-zero/open-algorithm-agents"):
                return 200, {}, {"id": 1515721584, "full_name": "race-to-zero/open-algorithm-agents"}
            if method == "GET" and url.endswith("/pulls/74"):
                return 200, {}, {
                    "state": "closed" if pr_state["merged"] else "open",
                    "merged": pr_state["merged"],
                    "head": {"sha": head_sha},
                    "merge_commit_sha": pr_state["merge_commit_sha"],
                }
            if method == "POST" and url.endswith("/dispatches"):
                return 204, {}, {}
            return 404, {}, {}

        with tempfile.TemporaryDirectory() as td:
            ledger_p = Path(td) / "ledger.jsonl"
            manifest_p = Path(td) / "manifest.sha256"
            manifest_p.write_text(f"{snap_sha}  snapshot.json\n", encoding="utf-8")
            rcpt_p = Path(td) / "receipt.json"
            rcpt_p.write_text(
                json.dumps({
                    "race_id": "O02",
                    "spec_version": 1,
                    "assumptions": ["submission_id=o02-v1-c1-31"],
                }),
                encoding="utf-8",
            )

            # Unmerged PR fails closed on dispatch.
            rep_open = reconcile_submission(
                pr_number=74, ledger_path=ledger_p, manifest_path=manifest_p,
                data_commit_sha=data_sha, transport=transport,
            )
            self.assertEqual(rep_open["status"], "pending_merge")
            with self.assertRaisesRegex(ReconcileError, "not merged"):
                reconcile_submission(
                    pr_number=74, ledger_path=ledger_p, manifest_path=manifest_p,
                    receipt_path=rcpt_p, dispatch_data=True, data_commit_sha=data_sha,
                    dispatch_token="tok-dummy", transport=transport,
                )

            # Merged PR dispatches both data lane & website snapshot cleanly (zero token leakage).
            pr_state["merged"] = True
            pr_state["merge_commit_sha"] = merge_sha
            rep_merged = reconcile_submission(
                pr_number=74, ledger_path=ledger_p, manifest_path=manifest_p,
                receipt_path=rcpt_p, dispatch_data=True, dispatch_site=True,
                data_commit_sha=data_sha, dispatch_token="tok-secret-never-print",
                transport=transport,
            )
            self.assertEqual(rep_merged["status"], "pending_data_lane")
            self.assertEqual(rep_merged["merge_commit_sha"], merge_sha)
            self.assertEqual(len(rep_merged["dispatched"]), 2)
            self.assertNotIn("tok-secret-never-print", json.dumps(rep_merged))

    def test_open_race_agent_txt_pure_ascii_and_reference_floors(self) -> None:
        for rel, expected in (
            (
                "challenges/O02/v1/agent.txt",
                ("Activation status: open", "O02-1 < 35", "O02-2 < 102", "O02-3 < 292", "0 points"),
            ),
            (
                "challenges/N03/v2/agent.txt",
                ("Activation status: open", "N03-1 < 28", "N03-2 < 62", "N03-3 < 118", "0 points"),
            ),
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            for b in raw:
                self.assertTrue(b in (9, 10, 13) or 32 <= b <= 126, f"Non-ASCII byte {b} in {rel}")
            text = raw.decode("ascii")
            for needle in expected:
                self.assertIn(needle, text, f"Missing {needle!r} in {rel}")


if __name__ == "__main__":
    unittest.main()
