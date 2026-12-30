# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for RSI@home optimiser publication workflow & durable replay invariants."""

from __future__ import annotations

import base64
import json
from pathlib import Path
import re
import tempfile
import unittest

from optimisers.acceptance import compute_receipt_sha256
from tools.publish_optimiser_receipt import verify_and_append_optimiser_receipt
from transparency.signing import load_keyring

REPO_ROOT = Path(__file__).resolve().parent.parent


def _b64(obj: dict) -> str:
    return base64.b64encode(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).decode("ascii")


class TestPublishOptimiserWorkflow(unittest.TestCase):
    def test_checkout_paths_are_workspace_relative_and_relocated(self) -> None:
        wf_path = REPO_ROOT / ".github" / "workflows" / "publish-optimiser-data.yml"
        wf = wf_path.read_text(encoding="utf-8")
        # Every actions/checkout step with a path: must stay relative to GITHUB_WORKSPACE.
        blocks = re.split(r"\n\s*-\s+name:", wf)
        found_submissions_checkout = False
        for blk in blocks:
            if "actions/checkout@" not in blk:
                continue
            m = re.search(r"^\s*path:\s*(.+)$", blk, re.MULTILINE)
            if m:
                raw_path = m.group(1).strip().strip('"').strip("'")
                self.assertFalse(
                    raw_path.startswith("/"),
                    f"actions/checkout path must be workspace-relative, got {raw_path!r}",
                )
                self.assertNotIn("..", Path(raw_path).parts)
                if "open-algorithm-agents" in blk:
                    found_submissions_checkout = True
                    self.assertEqual(raw_path, "_submissions_main")
        self.assertTrue(found_submissions_checkout)
        self.assertIn('mv _submissions_main "$RUNNER_TEMP/submissions-main"', wf)
        self.assertIn('submissions_root=Path(os.environ["RUNNER_TEMP"]) / "submissions-main"', wf)
        self.assertNotIn('Path("/tmp/submissions-main")', wf)

    def test_optimiser_replay_idempotent_and_rejects_silent_reroll(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            ledger = td / "ledger.jsonl"
            ledger.write_text("", encoding="utf-8")
            keyring = REPO_ROOT / "transparency" / "keyring.json"
            # Construct minimal valid Alpha-r3 confirmed receipt; stub signature check only.
            rec = {
                "schema_version": "rtz-optimiser-eval-receipt-v1",
                "dimension": "optimiser_benchmark",
                "proof_verified": False,
                "eligible_for_algorithm_record": False,
                "autonomous_production_promotion_allowed": False,
                "eligible_for_research_archive": True,
                "accepted": True,
                "contract_revision": "alpha-r3",
                "contract_sha256": "0" * 64,
                "evaluator_commit_sha": "a" * 40,
                "evaluation_id": "eval-pr1786-test-1",
                "evaluation_purpose": "initial_pr_evaluation",
                "race_id": "OPT-01",
                "spec_version": 1,
                "pr_number": 1786,
                "pr_head_sha": "b" * 40,
                "classification": "confirmed_improvement",
                "advances_incumbent": True,
                "incumbent_id": "opt_metropolis_v1",
                "incumbent_sbean_sha256": "1" * 64,
                "parent_id": "opt_metropolis_v1",
                "generation": 1,
                "suite_digest": "2" * 64,
                "confirmation_salt_sha256": "3" * 64,
                "paired_statistics": {"mean_delta": 0.14, "pair_ci98": [0.05, 0.21]},
                "sbean_sha256": "4" * 64,
                "eval_count_track": {"mean_nauc": 0.52, "median_nauc": 0.50, "worst_family_nauc": 0.10, "total_evals_consumed": 3600},
                "wall_clock_track": {"total_wall_seconds": 0.4, "nauc_per_second": 1.3},
                "optimiser_name": "opt01_test_v1",
                "signature": {"algorithm": "hybrid-ed25519-ml-dsa-65", "ed25519": "x", "ml_dsa_65": "y"},
            }
            rec["receipt_sha256"] = compute_receipt_sha256(rec)

            fake_inc = {"incumbent_id": "opt_metropolis_v1", "sbean_sha256": "1" * 64}
            with mock.patch("tools.publish_optimiser_receipt.verify_receipt_signature", return_value=(True, None)), \
                 mock.patch("tools.publish_optimiser_receipt.resolve_race_incumbent", return_value=fake_inc):
                first = verify_and_append_optimiser_receipt(
                    pr_number=1786,
                    pr_head_sha="b" * 40,
                    merge_commit_sha="c" * 40,
                    submission_id="opt01-test-v1",
                    race_id="OPT-01",
                    spec_version=1,
                    receipt_json_b64=_b64(rec),
                    owner_id=39216971,
                    owner_handle="Chokyotager",
                    ledger_path=ledger,
                    keyring_path=keyring,
                )
                self.assertFalse(first["already_present"])
                self.assertEqual(len(first["appended_event_ids"]), 2)

                # Exact replay returns already_present=True with zero duplicate events.
                replay = verify_and_append_optimiser_receipt(
                    pr_number=1786,
                    pr_head_sha="b" * 40,
                    merge_commit_sha="c" * 40,
                    submission_id="opt01-test-v1",
                    race_id="OPT-01",
                    spec_version=1,
                    receipt_json_b64=_b64(rec),
                    owner_id=39216971,
                    owner_handle="Chokyotager",
                    ledger_path=ledger,
                    keyring_path=keyring,
                )
                self.assertTrue(replay["already_present"])
                self.assertEqual(replay["appended_event_ids"], [])
                lines = [l for l in ledger.read_text(encoding="utf-8").splitlines() if l.strip()]
                self.assertEqual(len(lines), 2)

                # Silent re-roll (different receipt_sha256 without explicit_reevaluation) MUST fail closed.
                reroll = dict(rec)
                reroll["evaluation_id"] = "eval-pr1786-test-2"
                reroll["confirmation_salt_sha256"] = "9" * 64
                reroll["receipt_sha256"] = compute_receipt_sha256(reroll)
                with self.assertRaisesRegex(ValueError, "refusing silent replacement"):
                    verify_and_append_optimiser_receipt(
                        pr_number=1786,
                        pr_head_sha="b" * 40,
                        merge_commit_sha="c" * 40,
                        submission_id="opt01-test-v1",
                        race_id="OPT-01",
                        spec_version=1,
                        receipt_json_b64=_b64(reroll),
                        owner_id=39216971,
                        owner_handle="Chokyotager",
                        ledger_path=ledger,
                        keyring_path=keyring,
                    )

            # Smoke-check keyring loads cleanly.
            self.assertIsNotNone(load_keyring(keyring))


if __name__ == "__main__":
    unittest.main()
