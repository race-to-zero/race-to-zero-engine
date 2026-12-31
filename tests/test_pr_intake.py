# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for `tools.submit_pr` and `pipeline.pr_intake` (3-role PR pipeline)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pipeline import flags as p_flags
from pipeline import pr_intake as pi
from tools import operator_config as oc
from tools import submit_pr as spr
from transparency import signing as t_signing


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _make_sbean(label: str = "cand_a") -> bytes:
    return (
        f"#@sbean version=1\n#@kind bean\n#@race M03\n#@spec_version 1\n#@parent baseline\n"
        f"bean {label}(x: i32[B, 2]) -> (y: i32[B, 1]) {{\n  par p in 0..B {{\n"
        f"    y[p, 0] := x[p, 0] + x[p, 1]\n  }}\n}}\n"
    ).encode("utf-8")


def _make_pr_request(
    *,
    pr_number: int = 1,
    head_sha: str = "a" * 40,
    submission_id: str = "sub-001",
    race_id: str = "M03",
    spec_version: int = 1,
    track: str = "algorithm",
    candidate_name: str = "candidate.sbean",
    candidate_bytes: bytes | None = None,
    contract_sha256: str = "c" * 64,
    parent_id: str | None = "baseline",
    submitted_at_utc: str = "2026-12-28T21:00:00Z",
    extra_meta: dict | None = None,
    extra_files: list[pi.PRFile] | None = None,
) -> pi.PRIntakeRequest:
    data = candidate_bytes if candidate_bytes is not None else _make_sbean(submission_id.replace("-", "_"))
    meta = {
        "schema_version": "rtz-submission-metadata-v1",
        "race_id": race_id,
        "spec_version": spec_version,
        "submission_id": submission_id,
        "track": track,
        "candidate_file": candidate_name,
        "candidate_sha256": _sha256(data),
        "parent_id": parent_id,
        "contract_sha256": contract_sha256,
        "authorship_mode": "ai_assisted",
        "unpaid_ack": True,
        "contribution_consent": True,
    }
    if extra_meta:
        meta.update(extra_meta)
    base = f"submissions/{race_id}/v{spec_version}/{submission_id}"
    files = [
        pi.PRFile(f"{base}/{candidate_name}", data),
        pi.PRFile(f"{base}/metadata.json", (json.dumps(meta) + "\n").encode("utf-8")),
    ]
    if extra_files:
        files.extend(extra_files)
    return pi.PRIntakeRequest(
        pr_number=pr_number,
        head_sha=head_sha,
        author_id=424242,
        author_login="contributor",
        submitted_at_utc=submitted_at_utc,
        files=tuple(files),
    )


class TestSubmitPRTool(unittest.TestCase):
    def test_build_package_and_dry_run_submit(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_spr_") as td:
            cand = Path(td) / "cand.sbean"
            cand.write_bytes(_make_sbean())
            notes = Path(td) / "notes.md"
            notes.write_text("Derived locally without GPU.\n", encoding="utf-8")

            # Auto-populate canonical contract_sha256 from M03 v1 cases.json (positive path).
            pkg = spr.build_submission_package(
                submission_id="sub-m03-local",
                candidate_path=cand,
                notes_path=notes,
                out_dir=Path(td) / "out",
                unpaid_ack=True,
                contribution_consent=True,
            )
            self.assertEqual(pkg.rel_dir, "submissions/M03/v1/sub-m03-local")
            self.assertEqual(pkg.race_id, "M03")
            self.assertEqual(pkg.spec_version, 1)
            self.assertEqual(pkg.candidate_file, "candidate.sbean")
            self.assertEqual(len(pkg.files), 3)

            # Rejects .json (retired plan.json), .obean, .py, .cu, and JSON disguised as .sbean.
            bad_json = Path(td) / "plan.json"
            bad_json.write_text('{"race_id":"M03","spec_version":1,"plan":{}}\n', encoding="utf-8")
            with self.assertRaisesRegex(spr.SubmitPRError, "import-legacy"):
                spr.build_submission_package(
                    submission_id="bad-json",
                    candidate_path=bad_json,
                    out_dir=Path(td) / "out_json",
                    unpaid_ack=True,
                    contribution_consent=True,
                )
            bad_disguised = Path(td) / "disguised.sbean"
            bad_disguised.write_text('{"fake": true}\n', encoding="utf-8")
            with self.assertRaisesRegex(spr.SubmitPRError, "disguised"):
                spr.build_submission_package(
                    submission_id="bad-disguised",
                    candidate_path=bad_disguised,
                    out_dir=Path(td) / "out_disguised",
                    unpaid_ack=True,
                    contribution_consent=True,
                )
            bad_py = Path(td) / "exploit.py"
            bad_py.write_text("print(1)\n", encoding="utf-8")
            with self.assertRaisesRegex(spr.SubmitPRError, "ONLY"):
                spr.build_submission_package(
                    submission_id="bad-py",
                    candidate_path=bad_py,
                    out_dir=Path(td) / "out_py",
                    unpaid_ack=True,
                    contribution_consent=True,
                )
            obean = Path(td) / "opt.obean"
            obean.write_text("#@obean version=1\noptimiser o() {}\n", encoding="utf-8")
            with self.assertRaises(spr.SubmitPRError):
                spr.build_submission_package(
                    submission_id="bad-obean",
                    candidate_path=obean,
                    out_dir=Path(td) / "out2",
                    unpaid_ack=True,
                    contribution_consent=True,
                )

            # Default operator config forbids PR opening.
            denied_cfg = oc.default_operator_config()
            with self.assertRaises(spr.SubmitPRError):
                spr.open_submission_pr(pkg, operator_config=denied_cfg, dry_run=True)

            allowed_cfg = oc.default_operator_config(
                allow_pr_submit=True,
                operator_github_login="alice",
                operator_owner_id=12345,
            )
            # Negative path: mismatched contract_sha256 fails mandatory local preflight AND trips circuit breaker.
            breaker_file = Path(td) / "submit_breaker.json"
            bad_contract_pkg = spr.build_submission_package(
                submission_id="sub-m03-badsha",
                candidate_path=cand,
                notes_path=notes,
                out_dir=Path(td) / "out_badsha",
                contract_sha256="c" * 64,
                unpaid_ack=True,
                contribution_consent=True,
            )
            with self.assertRaisesRegex(spr.SubmitPRError, "CIRCUIT_BREAKER_TRIPPED"):
                spr.open_submission_pr(
                    bad_contract_pkg,
                    operator_config=allowed_cfg,
                    dry_run=True,
                    breaker_path=breaker_file,
                )
            self.assertTrue(spr.load_breaker_state(breaker_file)["tripped"])

            # Valid corrected package clears local trip but stays unverified_fresh -> batch_mode blocked!
            with self.assertRaisesRegex(spr.SubmitPRError, "CIRCUIT_BREAKER_UNVERIFIED_CLIENT"):
                spr.open_submission_pr(
                    pkg,
                    operator_config=allowed_cfg,
                    dry_run=True,
                    breaker_path=breaker_file,
                    batch_mode=True,
                )
            # Single canary PR succeeds while unverified_fresh.
            dry = spr.open_submission_pr(
                pkg,
                operator_config=allowed_cfg,
                dry_run=True,
                breaker_path=breaker_file,
            )
            self.assertFalse(spr.load_breaker_state(breaker_file)["tripped"])
            self.assertFalse(spr.load_breaker_state(breaker_file)["remote_screen_confirmed"])

            # Remote screening failure trips open_remote and blocks batch_mode.
            spr.record_remote_screen_outcome(
                pr_number=1999,
                ok=False,
                error_codes=["METADATA_MISSING_KEYS"],
                breaker_path=breaker_file,
            )
            with self.assertRaisesRegex(spr.SubmitPRError, "CIRCUIT_BREAKER_OPEN_REMOTE"):
                spr.open_submission_pr(
                    pkg,
                    operator_config=allowed_cfg,
                    dry_run=True,
                    breaker_path=breaker_file,
                    batch_mode=True,
                )

            # One successful remote screening unlocks batch_mode.
            spr.record_remote_screen_outcome(pr_number=2000, ok=True, breaker_path=breaker_file)
            dry_batch = spr.open_submission_pr(
                pkg,
                operator_config=allowed_cfg,
                dry_run=True,
                breaker_path=breaker_file,
                batch_mode=True,
            )
            self.assertEqual(dry_batch["status"], "dry_run")

            # Universal contributor-operated repair preserves candidate bytes & never fabricates consent.
            bad_dir = Path(td) / "legacy_wren" / "submissions" / "M03" / "v1" / "rep-test-01"
            bad_dir.mkdir(parents=True)
            (bad_dir / "candidate.sbean").write_bytes(cand.read_bytes())
            orig_sha = hashlib.sha256(cand.read_bytes()).hexdigest()
            (bad_dir / "metadata.json").write_text(
                json.dumps({
                    "schema_version": "rtz-submission-metadata-v1",
                    "submission_id": "rep-test-01",
                    "race_id": "M03",
                    "spec_version": 1,
                    "candidate_file": "candidate.sbean",
                    "candidate_sha256": orig_sha,
                    "parent_submission_id": "E-M03-v1-PR1",
                    "agent_alias": "WREN",
                    "github_handle": "code-rascal",
                    "research_thread": "#999",
                    "notes": "Preserved prose note.",
                }),
                encoding="utf-8",
            )
            rep_no_consent = spr.repair_submission_dir(bad_dir, out_dir=Path(td) / "rep_out_1" / "rep-test-01")
            self.assertFalse(rep_no_consent["ok"])
            self.assertEqual(rep_no_consent["candidate_sha256_preserved"], orig_sha)
            self.assertTrue(rep_no_consent["wrote_notes_md"])
            self.assertIn("METADATA_CONSENT_REQUIRED", rep_no_consent["preflight"]["error_codes"])
            rep_ok = spr.repair_submission_dir(
                bad_dir,
                out_dir=Path(td) / "rep_out_2" / "rep-test-01",
                unpaid_ack=True,
                contribution_consent=True,
            )
            self.assertTrue(rep_ok["ok"], rep_ok)
            self.assertEqual(rep_ok["candidate_sha256_preserved"], orig_sha)
            self.assertEqual(sorted(rep_ok["dropped_legacy_keys"]), ["agent_alias", "github_handle", "notes", "parent_submission_id", "research_thread"])
            self.assertEqual(dry["status"], "dry_run")
            self.assertEqual(dry["repo"], "race-to-zero/open-algorithm-agents")

            # Mocked runner confirms gh auth status is checked and PR opened cleanly.
            calls: list[list[str]] = []

            def fake_runner(cmd: list[str], cwd: Path | None) -> subprocess.CompletedProcess[str]:
                calls.append(cmd)
                if cmd[:3] == ["gh", "repo", "clone"]:
                    Path(cmd[4]).mkdir(parents=True, exist_ok=True)
                if cmd[:3] == ["gh", "pr", "create"]:
                    return subprocess.CompletedProcess(cmd, 0, "https://github.com/race-to-zero/open-algorithm-agents/pull/9\n", "")
                return subprocess.CompletedProcess(cmd, 0, "ok\n", "")

            live = spr.open_submission_pr(pkg, operator_config=allowed_cfg, runner=fake_runner)
            self.assertEqual(live["status"], "submitted")
            self.assertEqual(calls[0], ["gh", "auth", "status"])
            self.assertIn("open-algorithm-agents/pull/9", live["pr_url"])


class TestPRIntakePipeline(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory(prefix="rtz_pr_pipe_")
        self.root = Path(self._td.name)
        self.key_dir = self.root / "keys"
        self.priv, self.pub = t_signing.generate_ed25519_keypair(self.key_dir, "verifier-test-1")
        self.contract_sha = "c" * 64
        self.open_races = {
            "M03": {"status": "open", "spec_version": 1, "contract_sha256": self.contract_sha},
        }

    def tearDown(self) -> None:
        self._td.cleanup()

    def _enabled_cfg(self) -> p_flags.AutonomyConfig:
        return p_flags.AutonomyConfig(
            pipeline_enabled=True,
            intake_enabled=True,
            publication_enabled=True,
            gpu_dispatch_enabled=False,
        )

    def test_screening_rejections(self) -> None:
        screener = pi.ScreenRole()
        # Intake paused rejects cleanly.
        req = _make_pr_request()
        paused = screener.screen(req, intake_paused=True, open_races=self.open_races)
        self.assertFalse(paused.ok)
        self.assertEqual(paused.rejection_code, "intake_paused")

        # .obean outside OPT-* track.
        obean = b"#@obean version=1\noptimiser bad() {}\n"
        res_obean = screener.screen(
            _make_pr_request(candidate_name="candidate.obean", candidate_bytes=obean),
            intake_paused=False,
            open_races=self.open_races,
        )
        self.assertFalse(res_obean.ok)
        self.assertEqual(res_obean.rejection_code, "obean_wrong_track")

        # Symlink / control file / self-declared verdict / duplicate / contract mismatch.
        res_sym = screener.screen(
            _make_pr_request(extra_files=[pi.PRFile("submissions/M03/v1/sub-001/notes.md", b"x", mode="120000", file_type="symlink")]),
            intake_paused=False,
            open_races=self.open_races,
        )
        self.assertFalse(res_sym.ok)
        self.assertEqual(res_sym.rejection_code, "forbidden_file_type")

        res_verdict = screener.screen(
            _make_pr_request(extra_meta={"verdict": "accepted"}),
            intake_paused=False,
            open_races=self.open_races,
        )
        self.assertFalse(res_verdict.ok)
        self.assertEqual(res_verdict.rejection_code, "self_declared_field")

        res_contract = screener.screen(
            _make_pr_request(contract_sha256="d" * 64),
            intake_paused=False,
            open_races=self.open_races,
        )
        self.assertFalse(res_contract.ok)
        self.assertEqual(res_contract.rejection_code, "contract_digest_mismatch")

    def test_production_default_stays_disabled_and_signed_publish_flow(self) -> None:
        self.assertFalse(p_flags.AUTONOMOUS_PIPELINE_ENABLED)
        req = _make_pr_request(pr_number=10, head_sha="1" * 40, submission_id="sub-010")

        # Default disabled publisher refuses even with a valid signed receipt!
        pub_disabled = pi.PublishRole(
            state_root=self.root / "pub_disabled",
            verifier_public_key_path=self.pub,
            verifier_key_id="verifier-test-1",
        )
        pipe_disabled = pi.PRIntakePipeline(publisher=pub_disabled)
        out_disabled = pipe_disabled.run_once(
            req,
            intake_paused=False,
            open_races=self.open_races,
            incumbent_cost=80,
            verifier_fn=lambda sc, inc: {
                "proof_verified": True,
                "formal_replay_digest": sc.candidate_sha256,
                "cost": 48,
                "llm_judgement_used": False,
            },
            key_id="verifier-test-1",
            private_key_path=self.priv,
            current_contract_sha256=self.contract_sha,
        )
        self.assertFalse(out_disabled["published"])
        self.assertEqual(out_disabled["status"], "publication_disabled")

        # Enabled publisher succeeds, enforces idempotency, rejects stale head SHA & incumbent race.
        pub = pi.PublishRole(
            config=self._enabled_cfg(),
            stage_1_2_enabled=True,
            state_root=self.root / "pub_live",
            verifier_public_key_path=self.pub,
            verifier_key_id="verifier-test-1",
        )
        pipe = pi.PRIntakePipeline(publisher=pub)
        ok = pipe.run_once(
            req,
            intake_paused=False,
            open_races=self.open_races,
            incumbent_cost=80,
            verifier_fn=lambda sc, inc: {
                "proof_verified": True,
                "formal_replay_digest": sc.candidate_sha256,
                "cost": 48,
                "llm_judgement_used": False,
            },
            key_id="verifier-test-1",
            private_key_path=self.priv,
            current_contract_sha256=self.contract_sha,
        )
        self.assertTrue(ok["published"])
        self.assertEqual(ok["status"], "published")

        # Idempotent retry returns already_published.
        retry = pub.publish(
            ok["receipt"],
            current_pr_head_sha="1" * 40,
            current_contract_sha256=self.contract_sha,
        )
        self.assertTrue(retry["published"])
        self.assertEqual(retry["status"], "already_published")
        self.assertTrue(retry["idempotent_replay"])

        # Force-pushed PR head SHA rejected.
        moved = pub.publish(
            ok["receipt"],
            current_pr_head_sha="2" * 40,
            current_contract_sha256=self.contract_sha,
        )
        self.assertFalse(moved["published"])
        self.assertEqual(moved["status"], "head_sha_changed")

        # Concurrent PR tying incumbent (48) rejected (earlier entry preserved).
        req_tie = _make_pr_request(pr_number=11, head_sha="3" * 40, submission_id="sub-011")
        tie_res = pipe.run_once(
            req_tie,
            intake_paused=False,
            open_races=self.open_races,
            incumbent_cost=80,
            verifier_fn=lambda sc, inc: {
                "proof_verified": True,
                "formal_replay_digest": sc.candidate_sha256,
                "cost": 48,
                "llm_judgement_used": False,
            },
            key_id="verifier-test-1",
            private_key_path=self.priv,
            current_contract_sha256=self.contract_sha,
        )
        self.assertFalse(tie_res["published"])
        self.assertEqual(tie_res["status"], "incumbent_changed_no_improvement")

        # Partial publication failure (snapshot dispatch raises) rolls back local state cleanly.
        req_fail = _make_pr_request(pr_number=12, head_sha="4" * 40, submission_id="sub-012")

        def boom(_rec: dict) -> None:
            raise RuntimeError("snapshot dispatch offline")

        rb = pipe.run_once(
            req_fail,
            intake_paused=False,
            open_races=self.open_races,
            incumbent_cost=48,
            verifier_fn=lambda sc, inc: {
                "proof_verified": True,
                "formal_replay_digest": sc.candidate_sha256,
                "cost": 40,
                "llm_judgement_used": False,
            },
            key_id="verifier-test-1",
            private_key_path=self.priv,
            current_contract_sha256=self.contract_sha,
            snapshot_dispatch_fn=boom,
        )
        self.assertFalse(rb["published"])
        self.assertEqual(rb["status"], "rolled_back")
        self.assertTrue(rb["rolled_back"])
        # Confirm incumbent stayed at 48 (not corrupted to 40)!
        state = json.loads((self.root / "pub_live" / "data" / "competition" / "pr_publish_state.json").read_text(encoding="utf-8"))
        self.assertEqual(state["incumbents"]["M03:v1"]["cost"], 48)
        self.assertNotIn("12", state["published_prs"])

    def test_concurrent_reconciliation_deterministic_tie_break(self) -> None:
        rec = pi.reconcile_concurrent_prs(
            [
                {"pr_number": 5, "derived_cost": 44, "submitted_at_utc": "2026-12-28T21:05:00Z", "candidate_sha256": "b" * 64, "proof_verified": True},
                {"pr_number": 4, "derived_cost": 44, "submitted_at_utc": "2026-12-28T21:01:00Z", "candidate_sha256": "a" * 64, "proof_verified": True},
                {"pr_number": 6, "derived_cost": 50, "submitted_at_utc": "2026-12-28T21:00:00Z", "candidate_sha256": "c" * 64, "proof_verified": True},
            ],
            current_incumbent_cost=48,
        )
        self.assertEqual(rec["winner"]["pr_number"], 4)
        self.assertEqual(rec["new_incumbent_cost"], 44)
        reasons = {r["pr_number"]: r["reason"] for r in rec["rejected"]}
        self.assertEqual(reasons[5], "tied_earlier_entry_preserved")
        self.assertEqual(reasons[6], "superseded_by_better_concurrent_pr")


if __name__ == "__main__":
    unittest.main()
