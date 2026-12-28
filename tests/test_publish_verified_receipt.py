# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/publish_verified_receipt.py (H-07 fix).

Exercises real OpenSSL >= 3.5 hybrid-ed25519-ml-dsa-65 signing & verification
via `transparency.signing.verify_receipt_signature()` using ephemeral test keys.
"""

from __future__ import annotations

import base64
import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools.publish_verified_receipt import PublishReceiptError, verify_and_append_receipt
from tools.scoring import load_events_jsonl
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
        cost: int = 410,
        accepted: bool = True,
        strict_imp: bool = True,
        alg: str = ALG_HYBRID,
    ) -> dict:
        eff_head = head_sha or self.head_sha
        rcpt = build_verification_receipt(
            discovery_id=f"RTZ-{pr_number:06d}",
            race_id=race_id,
            spec_version=spec_version,
            spec_sha256="1" * 64,
            source_kind="json_plan",
            source_sha256="2" * 64,
            proof_engine="lean-4.14.0",
            accepted=accepted,
            cost=cost,
            theorem="RaceToZero.N03Competitive.checkCase_sound",
            axioms=["propext", "Quot.sound"],
            lean_version="Lean 4.14.0",
            assumptions=[
                f"pr_number={pr_number}",
                f"pr_head_sha={eff_head}",
                f"verifier_commit_sha={'b' * 40}",
                f"strict_improvement={strict_imp}",
                "incumbent_cost=524",
                "case_id=N03-1",
            ],
            verifier_key_id="ed-test-1",
            timestamp_utc="2026-12-28T23:00:00Z",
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

    def test_valid_hybrid_accept_then_duplicate_noop_and_incumbent_chain(self) -> None:
        s1 = self._make_signed(pr_number=12, cost=410)
        r1 = verify_and_append_receipt(
            pr_number=12,
            pr_head_sha=self.head_sha,
            submission_id="n03-v2-012",
            race_id="N03",
            spec_version=2,
            receipt_json_b64=_b64(s1),
            owner_id=39216971,
            owner_handle="Chokyotager",
            keyring_path=self.keyring_path,
            ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertTrue(r1["appended"])
        self.assertEqual(r1["status"], "appended")
        self.assertEqual(r1["cost"], 410)
        evs = load_events_jsonl(self.ledger_path)
        self.assertEqual([e["type"] for e in evs], ["race_registered", "plan_evaluated"])

        # Duplicate replay must be an idempotent no-op.
        r_dup = verify_and_append_receipt(
            pr_number=12,
            pr_head_sha=self.head_sha,
            submission_id="n03-v2-012",
            race_id="N03",
            spec_version=2,
            receipt_json_b64=_b64(s1),
            owner_id=39216971,
            owner_handle="Chokyotager",
            keyring_path=self.keyring_path,
            ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
        )
        self.assertFalse(r_dup["appended"])
        self.assertEqual(r_dup["status"], "duplicate_noop")
        self.assertEqual(len(load_events_jsonl(self.ledger_path)), 2)

        # Tied / worse PR must fail closed.
        s_tie = self._make_signed(pr_number=13, head_sha="c" * 40, cost=410)
        with self.assertRaisesRegex(PublishReceiptError, "No strict improvement"):
            verify_and_append_receipt(
                pr_number=13,
                pr_head_sha="c" * 40,
                submission_id="n03-v2-013",
                race_id="N03",
                spec_version=2,
                receipt_json_b64=_b64(s_tie),
                owner_id=39216971,
                owner_handle="Chokyotager",
                keyring_path=self.keyring_path,
                ledger_path=self.ledger_path,
                snapshot_path=self.snapshot_path,
            )

    def test_rejects_tampered_wrong_alg_closed_race_and_mismatched_pr(self) -> None:
        s_ok = self._make_signed(pr_number=21, cost=400)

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
        s_ed = self._make_signed(pr_number=22, cost=400, alg=ALG_ED25519)
        with self.assertRaisesRegex(PublishReceiptError, "hybrid-ed25519-ml-dsa-65"):
            verify_and_append_receipt(
                pr_number=22, pr_head_sha=self.head_sha, submission_id="sub-22",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ed),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 3. Closed / gm-held M03
        s_m03 = self._make_signed(pr_number=23, race_id="M03", spec_version=1, cost=48)
        with self.assertRaisesRegex(PublishReceiptError, "not cleared"):
            verify_and_append_receipt(
                pr_number=23, pr_head_sha=self.head_sha, submission_id="sub-23",
                race_id="M03", spec_version=1, receipt_json_b64=_b64(s_m03),
                owner_id=12345, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

        # 4. Mismatched PR number / head SHA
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

        # 5. Missing owner_id (never fabricated!)
        with self.assertRaisesRegex(PublishReceiptError, "owner_id"):
            verify_and_append_receipt(
                pr_number=21, pr_head_sha=self.head_sha, submission_id="sub-21",
                race_id="N03", spec_version=2, receipt_json_b64=_b64(s_ok),
                owner_id=None, keyring_path=self.keyring_path,
                ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

    def test_workflow_dispatch_inputs_and_api_match_helper(self) -> None:
        wf = (REPO_ROOT / ".github" / "workflows" / "publish-competition-data.yml").read_text(encoding="utf-8")
        for key in ("pr_number:", "pr_head_sha:", "submission_id:", "race_id:", "spec_version:", "receipt_json_b64:"):
            self.assertIn(key, wf)
        self.assertIn("verify_and_append_receipt", wf)
        self.assertNotIn("receipt.get(\"payload\"", wf)
        self.assertNotIn("from transparency.signing import ALG_HYBRID, load_keyring, verify_receipt\n", wf)


if __name__ == "__main__":
    unittest.main()
