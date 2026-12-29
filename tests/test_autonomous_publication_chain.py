# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Offline end-to-end test of the autonomous publication chain (zero founder steps).

Verifies that a genuine verified Safe Bean v2 `.sbean` submission propagates
end-to-end without any manual founder intervention:
  1. Lean 4.14.0 kernel replay (`checkers.replay.verify_sbean_bytes`) proves
     strict improvement over both baseline and shipped reference on `CL13-1`
     (19-comparator optimal stable sorting network vs 22 reference / 28 baseline).
  2. Hybrid post-quantum receipt (`hybrid-ed25519-ml-dsa-65`) is built and
     signed via `transparency.signing`.
  3. `tools.publish_verified_receipt.verify_and_append_receipt` verifies the
     hybrid signature, clean-room clearance, open status, and strict incumbent
     reduction, then appends to a temporary `ledger.jsonl` (never touching real
     `events/ledger.jsonl`!).
  4. Deterministic scoring (`tools.scoring.replay_events`) updates the case
     incumbent, awards 100 pilot points to the authenticated contributor, and
     records the progress graph step.
  5. `tools.export_snapshot.build_snapshot` exports a fresh snapshot reflecting
     the new verified entry, contributor leaderboard, progress graph, updated
     `last_scientific_record_utc`, and `last_synced_utc` (zero founder steps).
  6. Idempotency (`duplicate_noop`) and non-improving rejection (`cost >= 19`)
     are verified fail-closed.
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent

from checkers import replay as rtz_replay
from tools.export_snapshot import build_production_snapshot
from tools.publish_verified_receipt import PublishReceiptError, verify_and_append_receipt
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


def _lean_available() -> bool:
    if shutil.which("lean"):
        return True
    return (Path.home() / ".elan" / "bin" / "lean").is_file()


# Optimal 19-comparator sorting network for N=8 (Knuth Vol. 3 / Green-Bose-Nelson),
# strictly beating CL13-1 baseline (28) and shipped reference (22).
_CL13_1_OPTIMAL_19_SBEAN = """#@sbean version=2
#@kind alg
#@race CL13
#@spec_version 1
#@case CL13-1
#@parent baseline
alg cl13_1_opt19 {
  network stable_sort_net(width: 8, top_k: 8) {
    cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);
    cmp(4, 5); cmp(6, 7); cmp(4, 6); cmp(5, 7); cmp(5, 6);
    cmp(0, 4); cmp(2, 6); cmp(2, 4); cmp(1, 5); cmp(3, 7);
    cmp(3, 5); cmp(1, 2); cmp(3, 4); cmp(5, 6);
  }
}
"""


class TestAutonomousPublicationChain(unittest.TestCase):
    """End-to-end offline proof-to-snapshot autonomous publication verification."""

    @unittest.skipUnless(
        (_lean_available() or os.environ.get("RTZ_REQUIRE_LEAN") == "1")
        and supports_ml_dsa_65(),
        "Requires Lean 4.14.0 and OpenSSL >= 3.5 with ML-DSA-65 support.",
    )
    def test_sbean_to_signed_receipt_ledger_leaderboard_snapshot(self) -> None:
        real_ledger = REPO_ROOT / "events" / "ledger.jsonl"
        real_ledger_before = real_ledger.read_bytes() if real_ledger.exists() else b""

        sbean_bytes = _CL13_1_OPTIMAL_19_SBEAN.encode("utf-8")
        lean_rec = rtz_replay.verify_sbean_bytes(sbean_bytes)
        self.assertTrue(lean_rec["accepted"], lean_rec)
        self.assertEqual(lean_rec["cost"], 19)
        self.assertEqual(lean_rec["case_id"], "CL13-1")
        self.assertEqual(
            lean_rec["theorem"],
            "RaceToZero.Families.ComparatorNetwork.checkStableSortNet_sound",
        )
        self.assertTrue(
            set(lean_rec["axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"})
        )

        with tempfile.TemporaryDirectory(prefix="rtz_auto_pub_") as tmp:
            tmp_dir = Path(tmp)

            # 1. Build baseline production snapshot against empty temp ledger
            tmp_ledger = tmp_dir / "ledger.jsonl"
            tmp_ledger.write_text("", encoding="utf-8")
            base_snap_dict = build_production_snapshot(
                ledger_path=tmp_ledger,
                generated_at="2026-12-29T10:00:00Z",
            )
            tmp_snapshot = tmp_dir / "snapshot.json"
            tmp_snapshot.write_text(
                json.dumps(base_snap_dict, sort_keys=True, separators=(",", ":"), ensure_ascii=True),
                encoding="utf-8",
            )

            # 2. Generate ephemeral verifier hybrid PQ keypair + keyring
            ed_priv, ed_pub = generate_ed25519_keypair(tmp_dir, "verifier-ed-test")
            pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp_dir, "verifier-pq-test")
            keyring = {
                "schema_version": "rtz-keyring-v1",
                "keys": [
                    {
                        "key_id": "verifier-ed-test",
                        "roles": ["verifier"],
                        "algorithm": ALG_ED25519,
                        "status": "active",
                        "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                    },
                    {
                        "key_id": "verifier-pq-test",
                        "roles": ["verifier"],
                        "algorithm": ALG_ML_DSA_65,
                        "status": "active",
                        "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                    },
                ],
            }
            keyring_path = tmp_dir / "keyring.json"
            keyring_path.write_text(json.dumps(keyring, indent=2), encoding="utf-8")

            # 3. Build & hybrid-sign rtz-verification-receipt-v1
            pr_number = 901
            pr_head_sha = "a" * 40
            submission_id = "sub-cl13-opt19-test"
            verifier_commit_sha = "b" * 40
            event_ts = "2026-12-29T11:00:00Z"
            sync_ts = "2026-12-29T11:05:00Z"

            open_races = json.loads(
                (REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8")
            )
            cl13_entry = next(r for r in open_races["races"] if r["race_id"] == "CL13")
            spec_sha = cl13_entry["contract_sha256"]
            source_sha = hashlib.sha256(sbean_bytes).hexdigest()

            unsigned = build_verification_receipt(
                discovery_id=f"RTZ-{pr_number:06d}",
                race_id="CL13",
                spec_version=1,
                spec_sha256=spec_sha,
                source_kind="sbean",
                source_sha256=source_sha,
                canonical_plan_sha256=lean_rec["lowered_ir_sha256"],
                proof_engine="lean4",
                accepted=True,
                cost=19,
                theorem=lean_rec["theorem"],
                axioms=lean_rec["axioms"],
                lean_version=lean_rec["lean_version"],
                assumptions=[
                    f"pr_number={pr_number}",
                    f"pr_head_sha={pr_head_sha}",
                    f"submission_id={submission_id}",
                    "strict_improvement=True",
                    "verifier_repo_id=1515109377",
                    f"verifier_commit_sha={verifier_commit_sha}",
                    f"canonical_sbean_sha256={lean_rec['canonical_sbean_sha256']}",
                    f"lowered_ir_sha256={lean_rec['lowered_ir_sha256']}",
                    "incumbent_cost=22",
                    "case_id=CL13-1",
                    "case_baseline_cost=28",
                    "authorship_mode=agent",
                    "author_id=424242",
                    "author_login=auto-agent-test",
                ],
                verifier_key_id="verifier-ed-test",
                timestamp_utc=event_ts,
            )
            signed = sign_receipt(
                unsigned,
                ed_priv,
                "verifier-ed-test",
                algorithm=ALG_HYBRID,
                pq_private_key_path=pq_priv,
                pq_key_id="verifier-pq-test",
            )
            receipt_b64 = base64.b64encode(
                json.dumps(signed, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).decode("ascii")

            # 4. Autonomously publish receipt -> ledger (zero founder steps!)
            merge_sha = "c" * 40
            pub = verify_and_append_receipt(
                pr_number=pr_number,
                pr_head_sha=pr_head_sha,
                merge_commit_sha=merge_sha,
                require_merge_commit=True,
                submission_id=submission_id,
                race_id="CL13",
                spec_version=1,
                receipt_json_b64=receipt_b64,
                keyring_path=keyring_path,
                ledger_path=tmp_ledger,
                snapshot_path=tmp_snapshot,
                recorded_at_utc=event_ts,
            )
            self.assertTrue(pub["ok"])
            self.assertEqual(pub["status"], "appended")
            self.assertEqual(pub["cost"], 19)
            self.assertEqual(pub["case_id"], "CL13-1")
            self.assertEqual(pub["signature_algorithm"], ALG_HYBRID)

            # 5. Idempotency check
            dup = verify_and_append_receipt(
                pr_number=pr_number,
                pr_head_sha=pr_head_sha,
                merge_commit_sha=merge_sha,
                require_merge_commit=True,
                submission_id=submission_id,
                race_id="CL13",
                spec_version=1,
                receipt_json_b64=receipt_b64,
                keyring_path=keyring_path,
                ledger_path=tmp_ledger,
                snapshot_path=tmp_snapshot,
                recorded_at_utc=event_ts,
            )
            self.assertEqual(dup["status"], "duplicate_noop")

            # 6. Non-improving follow-up PR (cost == 19, tie) MUST fail closed
            unsigned_tie = dict(unsigned)
            unsigned_tie["discovery_id"] = "RTZ-000902"
            unsigned_tie["assumptions"] = [
                a.replace("pr_number=901", "pr_number=902").replace(
                    "submission_id=sub-cl13-opt19-test", "submission_id=sub-cl13-tie-test"
                )
                for a in unsigned["assumptions"]
            ]
            signed_tie = sign_receipt(
                unsigned_tie,
                ed_priv,
                "verifier-ed-test",
                algorithm=ALG_HYBRID,
                pq_private_key_path=pq_priv,
                pq_key_id="verifier-pq-test",
            )
            tie_b64 = base64.b64encode(
                json.dumps(signed_tie, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).decode("ascii")
            with self.assertRaises(PublishReceiptError):
                verify_and_append_receipt(
                    pr_number=902,
                    pr_head_sha=pr_head_sha,
                    submission_id="sub-cl13-tie-test",
                    race_id="CL13",
                    spec_version=1,
                    receipt_json_b64=tie_b64,
                    keyring_path=keyring_path,
                    ledger_path=tmp_ledger,
                    snapshot_path=tmp_snapshot,
                    recorded_at_utc=event_ts,
                )

            # 7. Deterministic replay -> case incumbent + 100 points + progress graph
            events = load_events_jsonl(tmp_ledger)
            replay_res = replay_events(events, mode="production")
            assert_replay_invariants(replay_res)
            self.assertIn(("CL13", 1, "CL13-1"), replay_res.case_incumbents)
            self.assertEqual(replay_res.case_incumbents[("CL13", 1, "CL13-1")]["work_cost"], 19)
            self.assertEqual(len(replay_res.contributors), 1)
            c0 = replay_res.contributors[0]
            self.assertEqual(c0.get("total_points", c0.get("points")), 100)

            # 8. Export snapshot from updated ledger -> leaderboard, entries, freshness timestamps
            updated_snap = build_production_snapshot(
                ledger_path=tmp_ledger,
                generated_at=sync_ts,
            )
            self.assertEqual(len(updated_snap["entries"]), 1)
            self.assertEqual(updated_snap["entries"][0]["race_id"], "CL13")
            self.assertEqual(updated_snap["entries"][0]["work_cost"], 19)
            self.assertEqual(updated_snap["entries"][0].get("merge_commit_sha"), merge_sha)
            self.assertEqual(len(updated_snap["contributors"]), 1)
            sc0 = updated_snap["contributors"][0]
            self.assertEqual(sc0.get("total_points", sc0.get("points")), 100)
            self.assertEqual(updated_snap["last_scientific_record_utc"], event_ts)
            self.assertEqual(updated_snap["last_synced_utc"], sync_ts)
            self.assertEqual(updated_snap["generated_at"], sync_ts)
            cl13_open = next(r for r in updated_snap["open_races"] if r["id"] == "CL13")
            self.assertEqual(cl13_open["case_incumbents"]["CL13-1"]["cost"], 19)
            self.assertEqual(cl13_open["case_incumbents"]["CL13-1"]["source"], "competitive_record")
            self.assertEqual(cl13_open["case_incumbents"]["CL13-1"]["entry_id"], "E-CL13-v1-PR901")

        # 9. Real repository ledger strictly untouched
        real_ledger_after = real_ledger.read_bytes() if real_ledger.exists() else b""
        self.assertEqual(real_ledger_before, real_ledger_after)
        self.assertEqual(len(real_ledger_after), 0)


if __name__ == "__main__":
    unittest.main()
