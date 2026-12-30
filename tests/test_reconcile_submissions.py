# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/reconcile_merged_prs.py, duplicate canonical_sbean_sha256 guard, and workflow safety."""

from __future__ import annotations

import base64
import copy
import json
from pathlib import Path
import tempfile
import unittest

from comms import discussions
from tools.publish_verified_receipt import PublishReceiptError, verify_and_append_receipt
from tools.reconcile_merged_prs import extract_receipt_blocks, reconcile_merged_prs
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


def _wrap_comment(rcpt: dict) -> str:
    return (
        "Verified merge complete.\n\n"
        "<details><summary>Signed hybrid verification receipt (rtz-verification-receipt-v1)</summary>\n"
        "```json\n"
        + json.dumps(rcpt, indent=2, sort_keys=True)
        + "\n```\n</details>\n"
    )


def _b64(obj: dict) -> str:
    return base64.b64encode(json.dumps(obj, sort_keys=True).encode("utf-8")).decode("ascii")


class TestReconcileWorkflowSafety(unittest.TestCase):
    def test_workflow_schedule_only_pinned_and_no_community_triggers(self) -> None:
        wf = REPO_ROOT / ".github" / "workflows" / "reconcile-submissions.yml"
        self.assertTrue(wf.is_file())
        text = wf.read_text(encoding="utf-8")
        self.assertIn('cron: "10,40 * * * *"', text)
        self.assertIn("--max-pages 30", text)
        self.assertIn("--per-page 100", text)
        self.assertIn("workflow_dispatch:", text)
        self.assertIn("group: reconcile-submissions", text)
        self.assertIn(
            "actions/create-github-app-token@acaece7d8da19e4b5d04e168913c70a76932682e", text
        )
        self.assertIn("809c73022dfbda5dc7c6c6908cb838d59cbbace61c02f4e6b5cbf0b3c456ca03", text)
        audit = discussions.audit_workflows_no_community_triggers([REPO_ROOT / ".github" / "workflows"])
        self.assertTrue(audit["ok"], audit)

    def test_extract_receipt_blocks(self) -> None:
        sample = {"receipt_version": "rtz-verification-receipt-v1", "cost": 31}
        blocks = extract_receipt_blocks(_wrap_comment(sample))
        self.assertEqual(len(blocks), 1)
        self.assertEqual(json.loads(blocks[0])["cost"], 31)
        self.assertEqual(extract_receipt_blocks("No receipt here."), [])

    def test_paginates_beyond_150_closed_prs(self) -> None:
        seen_pages: list[int] = []

        def transport(method: str, url: str, payload, headers):
            if url.endswith("/repos/race-to-zero/open-algorithm-agents"):
                return 200, {}, {"id": 1515721584, "full_name": "race-to-zero/open-algorithm-agents"}
            if "/pulls?state=closed" in url:
                import re as _re
                m = _re.search(r"[?&]page=(\d+)", url)
                page = int(m.group(1))
                seen_pages.append(page)
                if page in (1, 2):
                    return 200, {}, [
                        {"number": 1000 + page * 100 + i, "merged_at": None, "base": {"ref": "main"}}
                        for i in range(100)
                    ]
                return 200, {}, [
                    {
                        "number": 318,
                        "merged_at": "2026-12-29T16:59:06Z",
                        "base": {"ref": "main"},
                        "head": {"sha": "a" * 40},
                        "merge_commit_sha": "b" * 40,
                        "user": {"id": 39216971, "login": "Chokyotager"},
                    }
                ]
            if "/issues/318/comments" in url:
                return 200, {}, []
            return 404, {}, {}

        with tempfile.TemporaryDirectory() as td:
            summary = reconcile_merged_prs(
                ledger_path=Path(td) / "ledger.jsonl",
                transport=transport,
            )
        self.assertEqual(seen_pages, [1, 2, 3])
        self.assertEqual(summary["scanned_merged_prs"], 1)
        self.assertEqual(summary["no_receipt"], [318])


@unittest.skipUnless(supports_ml_dsa_65(), "OpenSSL >= 3.5 required for hybrid ML-DSA-65 tests")
class TestReconcileMergedPrsAndDuplicateGuard(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory(prefix="rtz_rec_")
        self.tmp = Path(self._td.name)
        self.ed_priv, self.ed_pub = generate_ed25519_keypair(self.tmp, "ed-rec-1")
        self.pq_priv, self.pq_pub = generate_ml_dsa_65_keypair(self.tmp, "pq-rec-1")
        self.keyring = {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": "ed-rec-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["verifier"],
                    "public_key_pem": self.ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                },
                {
                    "key_id": "pq-rec-1",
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

    def tearDown(self) -> None:
        self._td.cleanup()

    def _signed(
        self,
        *,
        pr_number: int,
        head_sha: str,
        sub_id: str,
        cost: int,
        sbean_sha: str,
        case_id: str = "O02-1",
        incumbent_cost: int = 35,
    ) -> dict:
        rcpt = build_verification_receipt(
            discovery_id=f"RTZ-{pr_number:06d}",
            race_id="O02",
            spec_version=1,
            spec_sha256="1" * 64,
            source_kind="sbean",
            source_sha256="2" * 64,
            proof_engine="lean-4.14.0",
            accepted=True,
            cost=cost,
            theorem="RaceToZero.O02TopK.checkTopKHammingLeK_sound",
            axioms=["Classical.choice", "Quot.sound", "propext"],
            lean_version="Lean 4.14.0",
            assumptions=[
                f"pr_number={pr_number}",
                f"pr_head_sha={head_sha}",
                f"verifier_commit_sha={'b' * 40}",
                "verifier_repo_id=1515109377",
                "strict_improvement=True",
                f"incumbent_cost={incumbent_cost}",
                f"canonical_sbean_sha256={sbean_sha}",
                f"lowered_ir_sha256={'5' * 64}",
                f"case_id={case_id}",
                "authorship_mode=ai_assisted",
                f"submission_id={sub_id}",
            ],
            verifier_key_id="ed-rec-1",
            timestamp_utc="2026-12-29T11:00:00Z",
            canonical_plan_sha256="3" * 64,
        )
        return sign_receipt(
            rcpt,
            self.ed_priv,
            "ed-rec-1",
            algorithm=ALG_HYBRID,
            pq_private_key_path=self.pq_priv,
            pq_key_id="pq-rec-1",
        )

    def test_duplicate_canonical_sbean_sha256_blocked_across_prs(self) -> None:
        sbean_sha = "a" * 64
        r1 = self._signed(pr_number=74, head_sha="1" * 40, sub_id="o02-v1-c1-31", cost=31, sbean_sha=sbean_sha)
        verify_and_append_receipt(
            pr_number=74, pr_head_sha="1" * 40, merge_commit_sha="9" * 40, require_merge_commit=True,
            submission_id="o02-v1-c1-31", race_id="O02", spec_version=1,
            receipt_json_b64=_b64(r1), owner_id=1001, owner_handle="alice",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
        )
        r2 = self._signed(pr_number=75, head_sha="2" * 40, sub_id="o02-v1-c1-30-dup", cost=30, sbean_sha=sbean_sha)
        with self.assertRaisesRegex(PublishReceiptError, "Duplicate canonical_sbean_sha256"):
            verify_and_append_receipt(
                pr_number=75, pr_head_sha="2" * 40, merge_commit_sha="8" * 40, require_merge_commit=True,
                submission_id="o02-v1-c1-30-dup", race_id="O02", spec_version=1,
                receipt_json_b64=_b64(r2), owner_id=1002, owner_handle="bob",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            )

    def test_recovers_merged_pr_rejects_forged_comment_and_blocks_dup_sbean(self) -> None:
        head74, merge74 = "1" * 40, "9" * 40
        head75, merge75 = "2" * 40, "8" * 40
        valid74 = self._signed(pr_number=74, head_sha=head74, sub_id="o02-v1-c1-31", cost=31, sbean_sha="c" * 64)
        forged74 = copy.deepcopy(valid74)
        forged74["cost"] = 1
        dup75 = self._signed(pr_number=75, head_sha=head75, sub_id="o02-v1-c1-30", cost=30, sbean_sha="c" * 64)

        def transport(method: str, url: str, payload: dict | None, headers: dict) -> tuple[int, dict, object]:
            if url.endswith("/repos/race-to-zero/open-algorithm-agents"):
                return 200, {}, {"id": 1515721584, "full_name": "race-to-zero/open-algorithm-agents"}
            if "/pulls?state=closed" in url:
                return 200, {}, [
                    {
                        "number": 75,
                        "merged_at": "2026-12-29T11:05:00Z",
                        "base": {"ref": "main"},
                        "head": {"sha": head75},
                        "merge_commit_sha": merge75,
                        "user": {"id": 1002, "login": "bob"},
                    },
                    {
                        "number": 74,
                        "merged_at": "2026-12-29T11:00:00Z",
                        "base": {"ref": "main"},
                        "head": {"sha": head74},
                        "merge_commit_sha": merge74,
                        "user": {"id": 1001, "login": "alice"},
                    },
                ]
            if "/issues/74/comments" in url:
                return 200, {}, [
                    {"body": _wrap_comment(valid74)},
                    {"body": _wrap_comment(forged74)},  # attacker tampered receipt posted later!
                ]
            if "/issues/75/comments" in url:
                return 200, {}, [{"body": _wrap_comment(dup75)}]
            return 404, {}, {}

        summary = reconcile_merged_prs(
            keyring_path=self.keyring_path,
            ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
            transport=transport,
        )
        self.assertEqual(summary["appended_count"], 1)
        self.assertEqual(summary["appended"][0]["entry_id"], "E-O02-v1-PR74")
        self.assertEqual(summary["appended"][0]["merge_commit_sha"], merge74)
        self.assertTrue(any(r["pr_number"] == 74 and "verification failed" in r["reason"] for r in summary["rejected_blocks"]))
        self.assertTrue(any(r["pr_number"] == 75 and "Duplicate canonical_sbean_sha256" in r["reason"] for r in summary["rejected_blocks"]))

        # Re-running is idempotent: PR #74 skipped cleanly, 0 appended.
        summary2 = reconcile_merged_prs(
            keyring_path=self.keyring_path,
            ledger_path=self.ledger_path,
            snapshot_path=self.snapshot_path,
            transport=transport,
        )
        self.assertEqual(summary2["appended_count"], 0)
        self.assertIn(74, summary2["skipped_existing"])
        self.assertEqual(len([e for e in load_events_jsonl(self.ledger_path) if e.get("type") == "plan_evaluated"]), 1)

    def test_historical_recovery_accepts_superseded_but_preserves_better_incumbent(self) -> None:
        from tools.scoring import replay_events

        # Newer, better record PR #200 (cost=28) already in ledger at 12:00Z.
        r_new = self._signed(pr_number=200, head_sha="a" * 40, sub_id="o02-v1-c1-28", cost=28, sbean_sha="a" * 64)
        verify_and_append_receipt(
            pr_number=200, pr_head_sha="a" * 40, merge_commit_sha="b" * 40, require_merge_commit=True,
            submission_id="o02-v1-c1-28", race_id="O02", spec_version=1,
            receipt_json_b64=_b64(r_new), owner_id=1002, owner_handle="bob",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            recorded_at_utc="2026-12-29T12:00:00Z",
        )
        # Older merged PR #150 (cost=31) was strictly better than baseline/ref (35) at 11:00Z.
        r_old = self._signed(pr_number=150, head_sha="c" * 40, sub_id="o02-v1-c1-31", cost=31, sbean_sha="c" * 64)
        # Non-historical mode rejects it because 31 >= current incumbent 28.
        with self.assertRaisesRegex(PublishReceiptError, "No strict improvement"):
            verify_and_append_receipt(
                pr_number=150, pr_head_sha="c" * 40, merge_commit_sha="d" * 40, require_merge_commit=True,
                submission_id="o02-v1-c1-31", race_id="O02", spec_version=1,
                receipt_json_b64=_b64(r_old), owner_id=1001, owner_handle="alice",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
                recorded_at_utc="2026-12-29T11:00:00Z",
            )
        # Historical recovery without merge_commit_sha MUST fail closed.
        with self.assertRaisesRegex(PublishReceiptError, "historical_recovery requires"):
            verify_and_append_receipt(
                pr_number=150, pr_head_sha="c" * 40, require_merge_commit=False,
                submission_id="o02-v1-c1-31", race_id="O02", spec_version=1,
                receipt_json_b64=_b64(r_old), owner_id=1001, owner_handle="alice",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
                recorded_at_utc="2026-12-29T11:00:00Z",
                historical_recovery=True,
            )
        # Valid historical recovery succeeds AND keeps PR #200 (cost=28) as active incumbent!
        rec = verify_and_append_receipt(
            pr_number=150, pr_head_sha="c" * 40, merge_commit_sha="d" * 40, require_merge_commit=True,
            submission_id="o02-v1-c1-31", race_id="O02", spec_version=1,
            receipt_json_b64=_b64(r_old), owner_id=1001, owner_handle="alice",
            keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
            recorded_at_utc="2026-12-29T11:00:00Z",
            historical_recovery=True,
        )
        self.assertTrue(rec["appended"])
        self.assertEqual(rec["incumbent_before"], 35)
        rep = replay_events(load_events_jsonl(self.ledger_path), mode="production")
        inc = rep.case_incumbents[("O02", 1, "O02-1")]
        self.assertEqual(inc["entry_id"], "E-O02-v1-PR200")
        self.assertEqual(inc["work_cost"], 28)
        # Historical PR that did NOT even beat incumbent at its own timestamp MUST be rejected.
        r_bad = self._signed(pr_number=160, head_sha="e" * 40, sub_id="o02-v1-c1-33", cost=33, sbean_sha="e" * 64)
        with self.assertRaisesRegex(PublishReceiptError, "at historical timestamp"):
            verify_and_append_receipt(
                pr_number=160, pr_head_sha="e" * 40, merge_commit_sha="f" * 40, require_merge_commit=True,
                submission_id="o02-v1-c1-33", race_id="O02", spec_version=1,
                receipt_json_b64=_b64(r_bad), owner_id=1003, owner_handle="carol",
                keyring_path=self.keyring_path, ledger_path=self.ledger_path, snapshot_path=self.snapshot_path,
                recorded_at_utc="2026-12-29T11:30:00Z",
                historical_recovery=True,
            )


if __name__ == "__main__":
    unittest.main()
