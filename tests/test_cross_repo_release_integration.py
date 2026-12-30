# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Cross-repo release gate conformance corpus & real Astro integration tests.

Test 1 runs everywhere (standalone CI, pure Python stdlib).
Tests 2 & 3 run automatically whenever sibling `race-to-zero.github.io` provides
the Wave 2 `scripts/verify-release-approval.mjs` CLI flags. When
`RTZ_REQUIRE_CROSS_REPO=1`, missing sibling repo or Node/npm tooling FAILS
instead of skipping.
"""

from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from security.release_gates import (
    ARTIFACT_EVIDENCE_SCHEMA_VERSION,
    RELEASE_DECISION_SCHEMA_VERSION,
    REVIEWER_REGISTRY_SCHEMA_VERSION,
    STAGE_CHECKS,
    TEST_EVIDENCE_SCHEMA_VERSION,
    TRUSTED_ENG_REPO,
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
    rr_rel = files.get("reviewer_registry")
    rr_bytes = (CORPUS_ROOT / rr_rel).read_bytes() if rr_rel else None
    rr_obj = json.loads(rr_bytes.decode("utf-8")) if rr_bytes is not None else None
    cur_rel = files.get("current_governance_registry")
    cur_obj = json.loads((CORPUS_ROOT / cur_rel).read_text(encoding="utf-8")) if cur_rel else None
    return evaluate_release_readiness(
        str(case["stage"]),
        decision=json.loads((CORPUS_ROOT / files["decision"]).read_text(encoding="utf-8")),
        github_pr=json.loads((CORPUS_ROOT / files["pr"]).read_text(encoding="utf-8")),
        github_reviews=json.loads((CORPUS_ROOT / files["reviews"]).read_text(encoding="utf-8")),
        test_evidence=json.loads(te_bytes.decode("utf-8")),
        artifact_manifest=json.loads(dm_bytes.decode("utf-8")),
        artifact_evidence=json.loads(ae_bytes.decode("utf-8")) if ae_bytes is not None else None,
        reviewer_registry=rr_obj,
        current_governance_registry=cur_obj,
        expected_artifact_tar_sha256=case.get("expected_artifact_tar_sha256"),  # type: ignore[arg-type]
        dispatcher_user_id=case.get("dispatcher_user_id"),  # type: ignore[arg-type]
        snapshot_bytes=(CORPUS_ROOT / files["snapshot"]).read_bytes(),
        artifact_tar_bytes=(CORPUS_ROOT / files["artifact_tar"]).read_bytes(),
        artifact_manifest_bytes=dm_bytes,
        artifact_evidence_bytes=ae_bytes,
        test_evidence_bytes=te_bytes,
        reviewer_registry_bytes=rr_bytes,
        dispatcher_login=str(case["dispatcher"]),
        now_utc=str(case["now_utc"]),
    )


def _require_cross_repo() -> bool:
    return os.environ.get("RTZ_REQUIRE_CROSS_REPO") == "1"


def _node_supports_wave2_flags() -> bool:
    if not NODE_VERIFIER.is_file() or shutil.which("node") is None:
        return False
    text = NODE_VERIFIER.read_text(encoding="utf-8")
    return "--artifact-evidence" in text and "--pack-deterministic-tar" in text


def _node_supports_reviewer_registry() -> bool:
    if not NODE_VERIFIER.is_file():
        return False
    return "--reviewer-registry" in NODE_VERIFIER.read_text(encoding="utf-8")


class TestCrossRepoReleaseIntegration(unittest.TestCase):
    def _ensure_cross_repo_ready(self, *, need_npm: bool = False) -> None:
        missing: list[str] = []
        if not NODE_VERIFIER.is_file():
            missing.append(f"missing {NODE_VERIFIER}")
        if shutil.which("node") is None:
            missing.append("missing node on PATH")
        if need_npm and shutil.which("npm") is None:
            missing.append("missing npm on PATH")
        if NODE_VERIFIER.is_file() and not _node_supports_wave2_flags():
            missing.append("verify-release-approval.mjs missing Wave 2 flags")
        if missing:
            msg = f"Cross-repo prerequisites unavailable: {', '.join(missing)}"
            if _require_cross_repo():
                self.fail(msg)
            self.skipTest(msg)

    def test_python_evaluates_all_30_corpus_cases(self) -> None:
        manifest = _load_corpus_manifest()
        cases = manifest["cases"]
        self.assertEqual(manifest["schema_version"], "rtz-release-corpus-v1")
        self.assertEqual(manifest["case_count"], 30)
        self.assertEqual(len(cases), 30)  # type: ignore[arg-type]

        for case in cases:  # type: ignore[union-attr]
            res = _eval_case_python(case)
            cid = case["case_id"]
            self.assertEqual(
                res["decision"],
                case["expected_decision"],
                f"{cid}: expected={case['expected_decision']} got={res['decision']} blockers={res['blockers']}",
            )
            if cid == "29_sole_founder_author_and_dispatcher_valid":
                self.assertTrue(res["founder_authorization_verified"])
                self.assertFalse(res["independent_human_security_approval_verified"])
                self.assertEqual(res["independent_human_security_approvals"], 0)
                self.assertFalse(res["multi_maintainer_quorum_verified"])
            reason_sub = str(case["expected_reason_substring"])
            if reason_sub:
                haystack = json.dumps(
                    {
                        "blockers": res["blockers"],
                        "rejected_reviews": res["github_approval_audit"]["rejected_reviews"],  # type: ignore[index]
                    }
                )
                self.assertIn(reason_sub, haystack, f"{cid}: missing {reason_sub!r} in {haystack}")

    def test_node_verifier_matches_python_on_all_30_corpus_cases(self) -> None:
        self._ensure_cross_repo_ready(need_npm=False)
        node_src = NODE_VERIFIER.read_text(encoding="utf-8")
        supports_registry = _node_supports_reviewer_registry()
        supports_cur_gov = "--current-governance-registry" in node_src
        supports_bf_only = "bootstrap_founder_only" in node_src
        supports_sole_founder = "sole_founder_dispatch_and_commit" in node_src

        manifest = _load_corpus_manifest()
        self.assertEqual(len(manifest["cases"]), 30)  # type: ignore[arg-type]
        mismatches: list[str] = []
        pending_registry_parity: list[str] = []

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
            if supports_registry and files.get("reviewer_registry"):
                cmd.extend(["--reviewer-registry", str(CORPUS_ROOT / files["reviewer_registry"])])
            if supports_cur_gov and files.get("current_governance_registry"):
                cmd.extend(["--current-governance-registry", str(CORPUS_ROOT / files["current_governance_registry"])])
            if supports_sole_founder and case.get("dispatcher_user_id") is not None:
                cmd.extend(["--dispatcher-user-id", str(case["dispatcher_user_id"])])
            if supports_sole_founder and case.get("expected_artifact_tar_sha256") is not None:
                cmd.extend(["--expected-artifact-tar-sha256", str(case["expected_artifact_tar_sha256"])])
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            node_decision = "PASS" if proc.returncode == 0 else "BLOCKED"
            if node_decision != py_res["decision"]:
                msg = (
                    f"{case['case_id']}: python={py_res['decision']} node={node_decision} "
                    f"stderr={proc.stderr.strip()}"
                )
                if not supports_registry and case["case_id"] in {
                    "17_unregistered_or_revoked_reviewer",
                    "21_two_reviewers_missing_founder_role",
                    "22_two_reviewers_missing_security_role",
                    "23_expired_or_self_appointed_registry",
                }:
                    pending_registry_parity.append(msg)
                elif not supports_cur_gov and case["case_id"] == "25_revoked_in_current_governance":
                    pending_registry_parity.append(msg)
                elif not supports_bf_only and case["case_id"] in {
                    "27_bootstrap_founder_only_stage0_valid",
                    "28_bootstrap_founder_only_missing_founder",
                }:
                    pending_registry_parity.append(msg)
                elif not supports_sole_founder and case["case_id"] in {
                    "29_sole_founder_author_and_dispatcher_valid",
                    "30_sole_founder_mismatched_artifact_intent",
                }:
                    pending_registry_parity.append(msg)
                else:
                    mismatches.append(msg)

        self.assertEqual(mismatches, [], f"Parity mismatches: {mismatches}")
        if pending_registry_parity:
            msg = (
                "Node verify-release-approval.mjs does not yet support --reviewer-registry "
                f"({pending_registry_parity[0]})"
            )
            if _require_cross_repo():
                self.fail(msg)
            self.skipTest(msg)

    def test_real_astro_build_cross_repo_parity(self) -> None:
        self._ensure_cross_repo_ready(need_npm=True)
        supports_registry = _node_supports_reviewer_registry()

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
            live_snap_path = SITE_ROOT / "src" / "data" / "snapshot.json"
            live_snap_obj = json.loads(live_snap_path.read_text(encoding="utf-8"))

            # Verify live Stage 2 open snapshot license clearance in Node (pinned site snapshot + current engine snapshot).
            lic_prov_path = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"
            lic_proc = subprocess.run(
                [
                    "node", str(NODE_VERIFIER),
                    "--check-open-races-licence",
                    "--snapshot", str(live_snap_path),
                    "--licence-provenance", str(lic_prov_path),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(lic_proc.returncode, 0, f"Node Stage 2 license check failed: {lic_proc.stdout}{lic_proc.stderr}")
            open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
            expected_open_ids = sorted(r["race_id"] for r in open_doc["races"])
            self.assertGreaterEqual(len(expected_open_ids), 53)
            site_open_ids = sorted(r["id"] for r in live_snap_obj["open_races"])
            self.assertEqual(sorted(json.loads(lic_proc.stdout)["open_race_ids"]), site_open_ids)
            self.assertTrue(set(site_open_ids).issubset(set(expected_open_ids)))

            eng_snap_path = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
            eng_lic_proc = subprocess.run(
                [
                    "node", str(NODE_VERIFIER),
                    "--check-open-races-licence",
                    "--snapshot", str(eng_snap_path),
                    "--licence-provenance", str(lic_prov_path),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(eng_lic_proc.returncode, 0, f"Node engine snapshot license check failed: {eng_lic_proc.stdout}{eng_lic_proc.stderr}")
            self.assertEqual(sorted(json.loads(eng_lic_proc.stdout)["open_race_ids"]), expected_open_ids)

            # Verify Stage 0 paused-empty parity against an isolated paused copy of snapshot.json.
            snap_obj = dict(live_snap_obj)
            snap_obj["fixture_mode"] = "production"
            snap_obj["intake_paused"] = True
            snap_obj["open_races"] = []
            if isinstance(snap_obj.get("counts"), dict):
                snap_obj["counts"] = {**snap_obj["counts"], "open_races": 0, "timing_only_races": 0, "draft_families": 144}
            snap_path = tmp / "stage0-snapshot.json"
            snap_path.write_bytes(_canon(snap_obj))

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
            site_sha = "2" * 40  # Immutable candidate commit A
            pr_head_b_sha = "3" * 40  # Approval PR head commit B (B != A)
            run_id = 888001
            repo_name = "race-to-zero/race-to-zero.github.io"
            wf = ".github/workflows/release-candidate.yml"
            wf_ref = f"{repo_name}/{wf}@refs/heads/main"
            now = "2026-12-28T16:10:00Z"
            created = "2026-12-28T16:00:00Z"
            expires = "2026-12-28T18:00:00Z"
            reg_expires = "2027-03-28T16:00:00Z"

            reg = {
                "schema_version": REVIEWER_REGISTRY_SCHEMA_VERSION,
                "registry_version": 1,
                "updated_utc": created,
                "expires_utc": reg_expires,
                "governance_source_repo": TRUSTED_ENG_REPO,
                "governance_commit_sha": eng_sha,
                "governance_policy": {
                    "stage_0_policy_mode": "bootstrap_founder_plus_security",
                    "min_distinct_orgs": 2,
                    "ai_or_bot_allowed": False,
                    "self_approval_allowed": False,
                    "require_reviewed_pr": True,
                    "allow_self_appointment": False,
                },
                "reviewers": [
                    {
                        "github_login": "sec-alice",
                        "github_user_id": 1001,
                        "org_id": "org-a",
                        "operator_id": "op-a",
                        "roles": ["security_reviewer"],
                        "status": "active",
                        "added_by_pr": 1,
                        "appointed_by": 1002,
                        "revoked_utc": None,
                        "expires_utc": None,
                    },
                    {
                        "github_login": "founder-bob",
                        "github_user_id": 1002,
                        "org_id": "org-b",
                        "operator_id": "op-b",
                        "roles": ["founder"],
                        "status": "active",
                        "added_by_pr": None,
                        "appointed_by": None,
                        "revoked_utc": None,
                        "expires_utc": None,
                    },
                ],
            }
            reg_bytes = _canon(reg)
            reg_sha = _sha256(reg_bytes)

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
                "cross_repo_provenance": {
                    "eng_repo": TRUSTED_ENG_REPO,
                    "eng_repo_commit_sha": eng_sha,
                    "snapshot_manifest_sha256": _sha256(b"astro-snap-manifest"),
                    "expansion_catalogue_sha256": _sha256(b"astro-expansion-catalogue"),
                    "contracts_sha256": _sha256(b"astro-contracts"),
                    "reviewer_registry_sha256": reg_sha,
                },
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
                "reviewer_registry_sha256": reg_sha,
                "policy_mode": "bootstrap_founder_plus_security",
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
                "head": {"sha": pr_head_b_sha},
                "user": {"login": "author-carol", "id": 2001, "type": "User"},
            }
            reviews = [
                {"id": 1, "state": "APPROVED", "commit_id": pr_head_b_sha, "submitted_at": "2026-12-28T16:02:00Z", "user": {"login": "sec-alice", "id": 1001, "type": "User"}},
                {"id": 2, "state": "APPROVED", "commit_id": pr_head_b_sha, "submitted_at": "2026-12-28T16:04:00Z", "user": {"login": "founder-bob", "id": 1002, "type": "User"}},
            ]

            py_ok = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec,
                github_pr=pr,
                github_reviews=reviews,
                test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")),
                artifact_evidence=ae,
                reviewer_registry=reg,
                snapshot_bytes=snap_bytes,
                artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes,
                artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes,
                reviewer_registry_bytes=reg_bytes,
                dispatcher_login="dispatcher-dave",
                now_utc=now,
            )
            self.assertEqual(py_ok["decision"], "PASS", py_ok["blockers"])

            # Verify Node agrees (PASS on clean, BLOCKED on tampered tar / missing attestation / single reviewer / revoked reviewer).
            ae_path = tmp / "artifact-evidence.json"
            te_path = tmp / "test-evidence.json"
            dec_path = tmp / "decision.json"
            pr_path = tmp / "pr.json"
            rev_path = tmp / "reviews.json"
            reg_path = tmp / "reviewer-registry.json"
            ae_path.write_bytes(ae_bytes)
            te_path.write_bytes(te_bytes)
            dec_path.write_bytes(_canon(dec))
            pr_path.write_bytes(_canon(pr))
            rev_path.write_bytes(_canon(reviews))
            reg_path.write_bytes(reg_bytes)

            def _run_node(d_p: Path, ae_p: Path, r_p: Path, t_sha: str, rr_p: Path = reg_path) -> int:
                cmd = [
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
                ]
                if supports_registry:
                    cmd.extend(["--reviewer-registry", str(rr_p)])
                return subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    check=False,
                ).returncode

            self.assertEqual(_run_node(dec_path, ae_path, rev_path, tar_sha), 0)

            # 1-byte tampered tar, missing attestation, single reviewer, revoked reviewer -> BLOCKED.
            tampered_tar = tar_bytes[:-1] + bytes([tar_bytes[-1] ^ 0x01])
            py_tar = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec, github_pr=pr, github_reviews=reviews, test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")), artifact_evidence=ae,
                reviewer_registry=reg,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tampered_tar,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes, reviewer_registry_bytes=reg_bytes,
                dispatcher_login="dispatcher-dave", now_utc=now,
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
                reviewer_registry=reg,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_m_bytes,
                test_evidence_bytes=te_bytes, reviewer_registry_bytes=reg_bytes,
                dispatcher_login="dispatcher-dave", now_utc=now,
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
                reviewer_registry=reg,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_bytes,
                test_evidence_bytes=te_bytes, reviewer_registry_bytes=reg_bytes,
                dispatcher_login="dispatcher-dave", now_utc=now,
            )
            self.assertEqual(py_one["decision"], "BLOCKED")
            rev_one_path = tmp / "reviews-one.json"
            rev_one_path.write_bytes(_canon(reviews[:1]))
            self.assertNotEqual(_run_node(dec_path, ae_path, rev_one_path, tar_sha), 0)

            reg_revoked = copy.deepcopy(reg)
            reg_revoked["reviewers"][0]["status"] = "revoked"
            reg_revoked["reviewers"][0]["revoked_utc"] = "2026-12-28T16:05:00Z"
            rr_rev_bytes = _canon(reg_revoked)
            ae_rev = copy.deepcopy(ae)
            ae_rev["cross_repo_provenance"]["reviewer_registry_sha256"] = _sha256(rr_rev_bytes)
            ae_rev_bytes = _canon(ae_rev)
            dec_rev = copy.deepcopy(dec)
            dec_rev["reviewer_registry_sha256"] = _sha256(rr_rev_bytes)
            dec_rev["artifact_evidence_sha256"] = _sha256(ae_rev_bytes)
            py_rev = evaluate_release_readiness(
                "stage_0_static_website",
                decision=dec_rev, github_pr=pr, github_reviews=reviews, test_evidence=te,
                artifact_manifest=json.loads(dm_bytes.decode("utf-8")), artifact_evidence=ae_rev,
                reviewer_registry=reg_revoked,
                snapshot_bytes=snap_bytes, artifact_tar_bytes=tar_bytes,
                artifact_manifest_bytes=dm_bytes, artifact_evidence_bytes=ae_rev_bytes,
                test_evidence_bytes=te_bytes, reviewer_registry_bytes=rr_rev_bytes,
                dispatcher_login="dispatcher-dave", now_utc=now,
            )
            self.assertEqual(py_rev["decision"], "BLOCKED")
            if supports_registry:
                reg_rev_path = tmp / "reviewer-registry-revoked.json"
                ae_rev_path = tmp / "ae-revoked.json"
                dec_rev_path = tmp / "dec-revoked.json"
                reg_rev_path.write_bytes(rr_rev_bytes)
                ae_rev_path.write_bytes(ae_rev_bytes)
                dec_rev_path.write_bytes(_canon(dec_rev))
                self.assertNotEqual(_run_node(dec_rev_path, ae_rev_path, rev_path, tar_sha, reg_rev_path), 0)

    def test_canonical_site_origin_matches_website(self) -> None:
        from security.site_origin import CANONICAL_SITE_ORIGIN

        origin_mjs = SITE_ROOT / "src" / "config" / "site-origin.mjs"
        if not origin_mjs.is_file():
            if _require_cross_repo():
                self.fail(f"Required sibling website file missing: {origin_mjs}")
            self.skipTest(f"Sibling website file not present: {origin_mjs}")

        node_bin = shutil.which("node")
        if not node_bin:
            if _require_cross_repo():
                self.fail("node binary required when RTZ_REQUIRE_CROSS_REPO=1")
            self.skipTest("node binary not installed")

        proc = subprocess.run(
            [
                node_bin,
                "--input-type=module",
                "-e",
                f"import {{ DEFAULT_SITE_ORIGIN }} from {json.dumps(origin_mjs.resolve().as_uri())}; console.log(DEFAULT_SITE_ORIGIN);",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertEqual(CANONICAL_SITE_ORIGIN, "https://racetozero.dev/")
        self.assertEqual(proc.stdout.strip(), CANONICAL_SITE_ORIGIN)


if __name__ == "__main__":
    unittest.main()
