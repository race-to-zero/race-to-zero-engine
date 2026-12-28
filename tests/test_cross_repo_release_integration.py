# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Cross-repo release gate conformance corpus & real Astro integration tests.

Test 1 runs everywhere (standalone CI, pure Python stdlib).
Tests 2 & 3 run automatically whenever sibling `race-to-zero.github.io` provides
the Wave 2 `scripts/verify-release-approval.mjs` CLI flags.
"""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from security.release_gates import (
    ARTIFACT_EVIDENCE_SCHEMA_VERSION,
    RELEASE_DECISION_SCHEMA_VERSION,
    STAGE_CHECKS,
    TEST_EVIDENCE_SCHEMA_VERSION,
    evaluate_release_readiness,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CORPUS_ROOT = REPO_ROOT / "challenges" / "corpus" / "release"
SITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"
NODE_VERIFIER = SITE_ROOT / "scripts" / "verify-release-approval.mjs"
_FORBIDDEN_SELF_CHECKS = frozenset(
    {
        "artifact_digest_bound_and_attested",
        "independent_human_security_approval",
        "founder_launch_approval",
    }
)


def _canon(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _load_corpus_manifest() -> dict[str, object]:
    return json.loads((CORPUS_ROOT / "manifest.json").read_text(encoding="utf-8"))


def _eval_case_python(case: dict[str, object]) -> dict[str, object]:
    files = case["files"]  # type: ignore[index]
    dm_bytes = (CORPUS_ROOT / files["dist_manifest"]).read_bytes()
    te_bytes = (CORPUS_ROOT / files["test_evidence"]).read_bytes()
    ae_rel = files["artifact_evidence"]
    ae_bytes = (CORPUS_ROOT / ae_rel).read_bytes() if ae_rel else None
    return evaluate_release_readiness(
        str(case["stage"]),
        decision=json.loads((CORPUS_ROOT / files["decision"]).read_text(encoding="utf-8")),
        github_pr=json.loads((CORPUS_ROOT / files["pr"]).read_text(encoding="utf-8")),
        github_reviews=json.loads((CORPUS_ROOT / files["reviews"]).read_text(encoding="utf-8")),
        test_evidence=json.loads(te_bytes.decode("utf-8")),
        artifact_manifest=json.loads(dm_bytes.decode("utf-8")),
        artifact_evidence=json.loads(ae_bytes.decode("utf-8")) if ae_bytes is not None else None,
        snapshot_bytes=(CORPUS_ROOT / files["snapshot"]).read_bytes(),
        artifact_tar_bytes=(CORPUS_ROOT / files["artifact_tar"]).read_bytes(),
        artifact_manifest_bytes=dm_bytes,
        artifact_evidence_bytes=ae_bytes,
        test_evidence_bytes=te_bytes,
        dispatcher_login=str(case["dispatcher"]),
        now_utc=str(case["now_utc"]),
    )


def _node_supports_wave2_flags() -> bool:
    if not NODE_VERIFIER.is_file() or shutil.which("node") is None:
        return False
    text = NODE_VERIFIER.read_text(encoding="utf-8")
    return "--artifact-evidence" in text and "--pack-deterministic-tar" in text


class TestCrossRepoReleaseIntegration(unittest.TestCase):
    def test_python_evaluates_all_12_corpus_cases(self) -> None:
        manifest = _load_corpus_manifest()
        cases = manifest["cases"]
        self.assertEqual(manifest["schema_version"], "rtz-release-corpus-v1")
        self.assertEqual(len(cases), 12)  # type: ignore[arg-type]

        for case in cases:  # type: ignore[union-attr]
            res = _eval_case_python(case)
            cid = case["case_id"]
            self.assertEqual(
                res["decision"],
                case["expected_decision"],
                f"{cid}: expected={case['expected_decision']} got={res['decision']} blockers={res['blockers']}",
            )
            reason_sub = str(case["expected_reason_substring"])
            if reason_sub:
                haystack = json.dumps(
                    {
                        "blockers": res["blockers"],
                        "rejected_reviews": res["github_approval_audit"]["rejected_reviews"],  # type: ignore[index]
                    }
                )
                self.assertIn(reason_sub, haystack, f"{cid}: missing {reason_sub!r} in {haystack}")

    def test_node_verifier_matches_python_on_all_12_corpus_cases(self) -> None:
        if not _node_supports_wave2_flags():
            self.skipTest("Sibling verify-release-approval.mjs Wave 2 flags not yet present")

        manifest = _load_corpus_manifest()
        for case in manifest["cases"]:  # type: ignore[union-attr]
            py_res = _eval_case_python(case)
            files = case["files"]
            dec_obj = json.loads((CORPUS_ROOT / files["decision"]).read_text(encoding="utf-8"))
            tar_sha = _sha256((CORPUS_ROOT / files["artifact_tar"]).read_bytes())
            cmd = [
                "node",
                str(NODE_VERIFIER),
                "--verify-decision",
                "--decision", str(CORPUS_ROOT / files["decision"]),
                "--pr", str(CORPUS_ROOT / files["pr"]),
                "--reviews", str(CORPUS_ROOT / files["reviews"]),
                "--test-evidence", str(CORPUS_ROOT / files["test_evidence"]),
                "--manifest", str(CORPUS_ROOT / files["dist_manifest"]),
                "--snapshot", str(CORPUS_ROOT / files["snapshot"]),
                "--site-sha", str(dec_obj["site_repo_commit_sha"]),
                "--pages-tar-sha", tar_sha,
                "--dispatcher", str(case["dispatcher"]),
                "--now", str(case["now_utc"]),
            ]
            if files["artifact_evidence"]:
                cmd.extend(["--artifact-evidence", str(CORPUS_ROOT / files["artifact_evidence"])])
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            node_decision = "PASS" if proc.returncode == 0 else "BLOCKED"
            self.assertEqual(
                node_decision,
                py_res["decision"],
                f"Parity mismatch on {case['case_id']}: python={py_res['decision']} node={node_decision} stderr={proc.stderr}",
            )

    def test_real_astro_build_cross_repo_parity(self) -> None:
        if not _node_supports_wave2_flags():
            self.skipTest("Sibling verify-release-approval.mjs Wave 2 flags not yet present")

        build = subprocess.run(
            ["npm", "run", "build"],
            cwd=str(SITE_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(build.returncode, 0, f"Astro build failed:\n{build.stdout}\n{build.stderr}")

        with tempfile.TemporaryDirectory(prefix="rtz_cross_repo_") as td:
            tmp = Path(td)
            dm_path = tmp / "dist-manifest.json"
            tar_path = tmp / "artifact.tar"
            dist_dir = SITE_ROOT / "dist"
            snap_path = SITE_ROOT / "src" / "data" / "snapshot.json"

            subprocess.run(
                ["node", str(NODE_VERIFIER), "--build-manifest", str(dist_dir), "--out", str(dm_path)],
                check=True,
                capture_output=True,
                text=True,
            )
            subprocess.run(
                ["node", str(NODE_VERIFIER), "--pack-deterministic-tar", str(dist_dir), "--out", str(tar_path)],
                check=True,
                capture_output=True,
                text=True,
            )
            subprocess.run(
                ["node", str(NODE_VERIFIER), "--verify-pages-tar", str(tar_path), "--manifest", str(dm_path)],
                check=True,
                capture_output=True,
                text=True,
            )

            dm_bytes = dm_path.read_bytes()
            tar_bytes = tar_path.read_bytes()
            snap_bytes = snap_path.read_bytes()
            dm_sha = _sha256(dm_bytes)
            tar_sha = _sha256(tar_bytes)
            snap_sha = _sha256(snap_bytes)
            eng_sha = "1" * 40
            site_sha = "2" * 40
            run_id = 888001
            repo_name = "race-to-zero/race-to-zero.github.io"
            wf = ".github/workflows/release-candidate.yml"
            wf_ref = f"{repo_name}/{wf}@refs/heads/main"
            now = "2026-12-28T16:10:00Z"
            created = "2026-12-28T16:00:00Z"
            expires = "2026-12-28T18:00:00Z"

            ae = {
                "schema_version": ARTIFACT_EVIDENCE_SCHEMA_VERSION,
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_sha,
                "snapshot_sha256": snap_sha,
                "dist_manifest_sha256": dm_sha,
                "artifact_tar_sha256": tar_sha,
                "candidate_run_id": run_id,
                "candidate_workflow": wf,
                "candidate_repository": repo_name,
                "deterministic_tar": True,
                "created_utc": created,
                "attestations": [
                    {
                        "subject_name": subj,
                        "subject_digest_sha256": dig,
                        "bundle_sha256": _sha256(f"bundle:{subj}:{dig}".encode("utf-8")),
                        "predicate_type": "https://slsa.dev/provenance/v1",
                        "workflow_ref": wf_ref,
                        "commit_sha": site_sha,
                        "run_id": run_id,
                        "verified_by": "gh-attestation-verify-local-integration",
                    }
                    for subj, dig in (
                        ("artifact.tar", tar_sha),
                        ("dist-manifest.json", dm_sha),
                        ("snapshot.json", snap_sha),
                    )
                ],
            }
            te = {
                "schema_version": TEST_EVIDENCE_SCHEMA_VERSION,
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_sha,
                "snapshot_sha256": snap_sha,
                "generated_utc": created,
                "expires_utc": expires,
                "ai_security_review_status": "passed",
                "findings": [],
                "autonomous_production_promotion_allowed": False,
                "checks": {
                    k: True for k in STAGE_CHECKS["stage_0_static_website"] if k not in _FORBIDDEN_SELF_CHECKS
                },
            }
            ae_bytes = _canon(ae)
            te_bytes = _canon(te)
            dec = {
                "schema_version": RELEASE_DECISION_SCHEMA_VERSION,
                "detached": True,
                "stage": "stage_0_static_website",
                "eng_repo_commit_sha": eng_sha,
                "site_repo_commit_sha": site_sha,
                "candidate_run_id": run_id,
                "snapshot_sha256": snap_sha,
                "artifact_tar_sha256": tar_sha,
                "dist_manifest_sha256": dm_sha,
                "artifact_evidence_sha256": _sha256(ae_bytes),
                "intake_status": "paused",
                "release_pr_repo": repo_name,
                "release_pr_number": 99,
                "authorized_human_reviewers": [
                    {"github_login": "sec-alice", "github_user_id": 1001, "org_id": "org-a"},
                    {"github_login": "founder-bob", "github_user_id": 1002, "org_id": "org-b"},
                ],
                "test_evidence_sha256": _sha256(te_bytes),
                "created_utc": created,
                "expires_utc": expires,
            }
            pr = {
                "number": 99,
                "base": {"repo": {"full_name": repo_name}},
                "head": {"sha": site_sha},
                "user": {"login": "author-carol", "id": 2001, "type": "User"},
            }
            reviews = [
                {"id": 1, "state": "APPROVED", "commit_id": site_sha, "submitted_at": "2026-12-28T16:02:00Z", "user": {"login": "sec-alice", "id": 1001, "type": "User"}},
                {"id": 2, "state": "APPROVED", "commit_id": site_sha, "submitted_at": "2026-12-28T16:04:00Z", "user": {"login": "founder-bob", "id": 1002, "type": "User"}},
            ]

            py_ok = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec,
                github_pr=pr,
                github_reviews=reviews,
                test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")),
                artifact_evidence=ae,
                snapshot_bytes=snap_bytes,
                artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes,
                artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes,
                dispatcher_login="dispatcher-dave",
                now_utc=now,
            )
            self.assertEqual(py_ok["decision"], "PASS", py_ok["blockers"])

            # Verify Node agrees (PASS on clean, BLOCKED on tampered tar / missing attestation / single reviewer).
            ae_path = tmp / "artifact-evidence.json"
            te_path = tmp / "test-evidence.json"
            dec_path = tmp / "decision.json"
            pr_path = tmp / "pr.json"
            rev_path = tmp / "reviews.json"
            ae_path.write_bytes(ae_bytes)
            te_path.write_bytes(te_bytes)
            dec_path.write_bytes(_canon(dec))
            pr_path.write_bytes(_canon(pr))
            rev_path.write_bytes(_canon(reviews))

            def _run_node(d_p: Path, ae_p: Path, r_p: Path, t_sha: str) -> int:
                return subprocess.run(
                    [
                        "node", str(NODE_VERIFIER), "--verify-decision",
                        "--decision", str(d_p),
                        "--pr", str(pr_path),
                        "--reviews", str(r_p),
                        "--snapshot", str(snap_path),
                        "--manifest", str(dm_path),
                        "--artifact-evidence", str(ae_p),
                        "--test-evidence", str(te_path),
                        "--site-sha", site_sha,
                        "--pages-tar-sha", t_sha,
                        "--dispatcher", "dispatcher-dave",
                        "--now", now,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                ).returncode

            self.assertEqual(_run_node(dec_path, ae_path, rev_path, tar_sha), 0)

            # 1-byte tampered tar, missing attestation, single reviewer -> BOTH Python and Node BLOCKED.
            tampered_tar = tar_bytes[:-1] + bytes([tar_bytes[-1] ^ 0x01])
            py_tar = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec, github_pr=pr, github_reviews=reviews, test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")), artifact_evidence=ae,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tampered_tar,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes, dispatcher_login="dispatcher-dave", now_utc=now,
            )
            self.assertEqual(py_tar["decision"], "BLOCKED")
            self.assertNotEqual(_run_node(dec_path, ae_path, rev_path, _sha256(tampered_tar)), 0)

            ae_missing = copy.deepcopy(ae)
            ae_missing["attestations"] = ae_missing["attestations"][:2]
            ae_m_bytes = _canon(ae_missing)
            dec_m = copy.deepcopy(dec)
            dec_m["artifact_evidence_sha256"] = _sha256(ae_m_bytes)
            py_att = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec_m, github_pr=pr, github_reviews=reviews, test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")), artifact_evidence=ae_missing,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_m_bytes,
                test_evidence_bytes=te_bytes, dispatcher_login="dispatcher-dave", now_utc=now,
            )
            self.assertEqual(py_att["decision"], "BLOCKED")
            ae_m_path = tmp / "ae-missing.json"
            dec_m_path = tmp / "dec-missing.json"
            ae_m_path.write_bytes(ae_m_bytes)
            dec_m_path.write_bytes(_canon(dec_m))
            self.assertNotEqual(_run_node(dec_m_path, ae_m_path, rev_path, tar_sha), 0)

            py_one = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec, github_pr=pr, github_reviews=reviews[:1], test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")), artifact_evidence=ae,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes, dispatcher_login="dispatcher-dave", now_utc=now,
            )
            self.assertEqual(py_one["decision"], "BLOCKED")
            rev_one_path = tmp / "reviews-one.json"
            rev_one_path.write_bytes(_canon(reviews[:1]))
            self.assertNotEqual(_run_node(dec_path, ae_path, rev_one_path, tar_sha), 0)


if __name__ == "__main__":
    unittest.main()
