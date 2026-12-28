# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""SYNTHETIC REHEARSAL FIXTURE — NOT REAL APPROVAL.

Offline end-to-end rehearsal exercising all 8 mandatory release-gate scenarios
using the real ``snapshots/public/snapshot.json`` bytes, a deterministic
``dist`` tarball, and all 4 canonical schemas:
- ``rtz-dist-manifest-v1``
- ``rtz-artifact-evidence-v1``
- ``rtz-test-evidence-v1``
- ``rtz-release-decision-v1`` (detached: true)

CLI:
    python3 -m security.release_rehearsal [--json]
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import io
import json
from pathlib import Path
import tarfile
from typing import Any, Sequence

from .release_gates import (
    ARTIFACT_EVIDENCE_SCHEMA_VERSION,
    DIST_MANIFEST_SCHEMA_VERSION,
    RELEASE_DECISION_SCHEMA_VERSION,
    REVIEWER_REGISTRY_SCHEMA_VERSION,
    STAGE_CHECKS,
    TEST_EVIDENCE_SCHEMA_VERSION,
    TRUSTED_CANDIDATE_WORKFLOW,
    evaluate_release_readiness,
    verify_attestation_statement,
)
import tempfile

REHEARSAL_BANNER = "SYNTHETIC REHEARSAL FIXTURE — NOT REAL APPROVAL"
_NOW = "2026-12-28T15:30:00Z"
_CREATED = "2026-12-28T15:00:00Z"
_EXPIRES = "2026-12-28T17:00:00Z"
_ENG_SHA = "1" * 40
_SITE_SHA = "2" * 40
_REPO_NAME = "race-to-zero/race-to-zero.github.io"
_PR_NUMBER = 42
_CANDIDATE_RUN_ID = 777001
_CANDIDATE_WORKFLOW = ".github/workflows/release-candidate.yml"
_WORKFLOW_REF = f"{_REPO_NAME}/{_CANDIDATE_WORKFLOW}@refs/heads/main"
_FORBIDDEN_SELF_CHECKS = frozenset(
    {
        "artifact_digest_bound_and_attested",
        "independent_human_security_approval",
        "founder_launch_approval",
    }
)


def _canonical_bytes(obj: dict[str, Any]) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def _canonical_sha256(obj: dict[str, Any]) -> str:
    return hashlib.sha256(_canonical_bytes(obj)).hexdigest()


def _make_synthetic_dist_and_tar(snapshot_bytes: bytes) -> tuple[bytes, dict[str, Any]]:
    entries = [
        ("index.html", b"<!doctype html><title>Race to Zero synthetic rehearsal</title>\n"),
        ("snapshot.json", snapshot_bytes),
    ]
    entries.sort(key=lambda item: item[0])
    buf = io.BytesIO()
    manifest_files: list[dict[str, Any]] = []
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for rel_path, data in entries:
            info = tarfile.TarInfo(name=rel_path)
            info.size = len(data)
            info.mtime = 0
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            info.mode = 0o644
            tf.addfile(info, io.BytesIO(data))
            manifest_files.append(
                {
                    "path": rel_path,
                    "sha256": hashlib.sha256(data).hexdigest(),
                    "bytes": len(data),
                }
            )
    dist_manifest = {
        "schema_version": DIST_MANIFEST_SCHEMA_VERSION,
        "files": manifest_files,
    }
    return buf.getvalue(), dist_manifest


def _make_attestation_entries(
    *,
    tar_sha: str,
    manifest_sha: str,
    snapshot_sha: str,
    commit_sha: str = _SITE_SHA,
    run_id: int = _CANDIDATE_RUN_ID,
    workflow_ref: str = _WORKFLOW_REF,
) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for subj, digest in (
        ("artifact.tar", tar_sha),
        ("dist-manifest.json", manifest_sha),
        ("snapshot.json", snapshot_sha),
    ):
        out.append(
            {
                "subject_name": subj,
                "subject_digest_sha256": digest,
                "bundle_sha256": hashlib.sha256(f"bundle:{subj}:{digest}".encode("utf-8")).hexdigest(),
                "predicate_type": "https://slsa.dev/provenance/v1",
                "workflow_ref": workflow_ref,
                "commit_sha": commit_sha,
                "run_id": run_id,
                "verified_by": "gh-attestation-verify-synthetic-rehearsal",
            }
        )
    return out


def _build_baseline_fixture() -> dict[str, Any]:
    snap_path = Path(__file__).resolve().parent.parent / "snapshots" / "public" / "snapshot.json"
    snapshot_bytes = snap_path.read_bytes()
    snapshot_sha = hashlib.sha256(snapshot_bytes).hexdigest()
    tar_bytes, dist_manifest = _make_synthetic_dist_and_tar(snapshot_bytes)
    tar_sha = hashlib.sha256(tar_bytes).hexdigest()
    manifest_sha = _canonical_sha256(dist_manifest)

    artifact_evidence = {
        "schema_version": ARTIFACT_EVIDENCE_SCHEMA_VERSION,
        "eng_repo_commit_sha": _ENG_SHA,
        "site_repo_commit_sha": _SITE_SHA,
        "snapshot_sha256": snapshot_sha,
        "dist_manifest_sha256": manifest_sha,
        "artifact_tar_sha256": tar_sha,
        "candidate_run_id": _CANDIDATE_RUN_ID,
        "candidate_workflow": _CANDIDATE_WORKFLOW,
        "candidate_repository": _REPO_NAME,
        "deterministic_tar": True,
        "created_utc": _CREATED,
        "attestations": _make_attestation_entries(
            tar_sha=tar_sha,
            manifest_sha=manifest_sha,
            snapshot_sha=snapshot_sha,
        ),
    }
    test_evidence = {
        "schema_version": TEST_EVIDENCE_SCHEMA_VERSION,
        "eng_repo_commit_sha": _ENG_SHA,
        "site_repo_commit_sha": _SITE_SHA,
        "snapshot_sha256": snapshot_sha,
        "generated_utc": _CREATED,
        "expires_utc": _EXPIRES,
        "ai_security_review_status": "passed",
        "findings": [],
        "autonomous_production_promotion_allowed": False,
        "checks": {
            name: True
            for name in STAGE_CHECKS["stage_0_static_website"]
            if name not in _FORBIDDEN_SELF_CHECKS
        },
    }
    decision = {
        "schema_version": RELEASE_DECISION_SCHEMA_VERSION,
        "detached": True,
        "stage": "stage_0_static_website",
        "eng_repo_commit_sha": _ENG_SHA,
        "site_repo_commit_sha": _SITE_SHA,
        "candidate_run_id": _CANDIDATE_RUN_ID,
        "snapshot_sha256": snapshot_sha,
        "artifact_tar_sha256": tar_sha,
        "dist_manifest_sha256": manifest_sha,
        "artifact_evidence_sha256": _canonical_sha256(artifact_evidence),
        "intake_status": "paused",
        "release_pr_repo": _REPO_NAME,
        "release_pr_number": _PR_NUMBER,
        "authorized_human_reviewers": [
            {
                "github_login": "sec-human-alice",
                "github_user_id": 1001,
                "org_id": "org-security",
            },
            {
                "github_login": "founder-human-bob",
                "github_user_id": 1002,
                "org_id": "org-founder",
            },
        ],
        "test_evidence_sha256": _canonical_sha256(test_evidence),
        "created_utc": _CREATED,
        "expires_utc": _EXPIRES,
    }
    github_pr = {
        "number": _PR_NUMBER,
        "base": {"repo": {"full_name": _REPO_NAME}},
        "head": {"sha": _SITE_SHA},
        "user": {"login": "release-author-carol", "id": 2001, "type": "User"},
    }
    github_reviews = [
        {
            "id": 1,
            "state": "APPROVED",
            "commit_id": _SITE_SHA,
            "submitted_at": "2026-12-28T15:10:00Z",
            "user": {"login": "sec-human-alice", "id": 1001, "type": "User"},
        },
        {
            "id": 2,
            "state": "APPROVED",
            "commit_id": _SITE_SHA,
            "submitted_at": "2026-12-28T15:12:00Z",
            "user": {"login": "founder-human-bob", "id": 1002, "type": "User"},
        },
    ]
    return {
        "snapshot_bytes": snapshot_bytes,
        "artifact_tar_bytes": tar_bytes,
        "artifact_manifest": dist_manifest,
        "artifact_evidence": artifact_evidence,
        "test_evidence": test_evidence,
        "decision": decision,
        "github_pr": github_pr,
        "github_reviews": github_reviews,
        "dispatcher_login": "dispatcher-dave",
    }


def _rebind_test_evidence(decision: dict[str, Any], te: dict[str, Any]) -> None:
    decision["test_evidence_sha256"] = _canonical_sha256(te)


def run_all_rehearsals() -> dict[str, Any]:
    """Run all 8 offline release-gate rehearsal scenarios (synthetic, zero side effects)."""
    base = _build_baseline_fixture()

    def _eval(stage: str, fix: dict[str, Any], *, now: str = _NOW) -> dict[str, Any]:
        return evaluate_release_readiness(
            stage,
            decision=fix["decision"],
            github_pr=fix["github_pr"],
            github_reviews=fix["github_reviews"],
            test_evidence=fix["test_evidence"],
            artifact_manifest=fix["artifact_manifest"],
            artifact_evidence=fix["artifact_evidence"],
            snapshot_bytes=fix["snapshot_bytes"],
            artifact_tar_bytes=fix["artifact_tar_bytes"],
            dispatcher_login=fix["dispatcher_login"],
            now_utc=now,
        )

    # 1. Valid synthetic Stage 0 rehearsal -> PASS
    s1 = _eval("stage_0_static_website", copy.deepcopy(base))

    # 2. Missing GitHub approval -> BLOCKED
    f2 = copy.deepcopy(base)
    f2["github_reviews"] = []
    s2 = _eval("stage_0_static_website", f2)

    # 3. Stale commit approval & expired decision -> BLOCKED
    f3 = copy.deepcopy(base)
    f3["github_reviews"][0]["commit_id"] = "9" * 40
    s3 = _eval("stage_0_static_website", f3, now="2026-12-28T19:00:00Z")

    # 4. Inconsistent eng SHA, snapshot mismatch & tampered tar -> BLOCKED
    f4 = copy.deepcopy(base)
    f4["test_evidence"]["eng_repo_commit_sha"] = "8" * 40
    _rebind_test_evidence(f4["decision"], f4["test_evidence"])
    f4["snapshot_bytes"] = f4["snapshot_bytes"] + b" "
    f4["artifact_tar_bytes"] = f4["artifact_tar_bytes"] + b"\x00"
    s4 = _eval("stage_0_static_website", f4)

    # 5. All 5 unauthorized approval variants -> BLOCKED
    unauth_variants: dict[str, str] = {}
    for variant_name, mutator in (
        ("pr_author_self", lambda f: f["github_reviews"].__setitem__(0, {"id": 10, "state": "APPROVED", "commit_id": _SITE_SHA, "submitted_at": "2026-12-28T15:11:00Z", "user": {"login": "release-author-carol", "id": 2001, "type": "User"}})),
        ("dispatcher_self", lambda f: f["github_reviews"].__setitem__(0, {"id": 11, "state": "APPROVED", "commit_id": _SITE_SHA, "submitted_at": "2026-12-28T15:11:00Z", "user": {"login": "dispatcher-dave", "id": 1001, "type": "User"}})),
        ("bot_account", lambda f: f["github_reviews"].__setitem__(0, {"id": 12, "state": "APPROVED", "commit_id": _SITE_SHA, "submitted_at": "2026-12-28T15:11:00Z", "user": {"login": "sec-human-alice", "id": 1001, "type": "Bot"}})),
        ("ai_agent_login", lambda f: f["github_reviews"].__setitem__(0, {"id": 13, "state": "APPROVED", "commit_id": _SITE_SHA, "submitted_at": "2026-12-28T15:11:00Z", "user": {"login": "claude-security-bot", "id": 1001, "type": "User"}})),
        ("unauthorised_user", lambda f: f["github_reviews"].__setitem__(0, {"id": 14, "state": "APPROVED", "commit_id": _SITE_SHA, "submitted_at": "2026-12-28T15:11:00Z", "user": {"login": "random-stranger", "id": 9999, "type": "User"}})),
    ):
        fv = copy.deepcopy(base)
        mutator(fv)
        res = _eval("stage_0_static_website", fv)
        unauth_variants[variant_name] = res["decision"]

    s5_all_blocked = all(v == "BLOCKED" for v in unauth_variants.values())

    # 6. Stale / failing test evidence -> BLOCKED
    f6 = copy.deepcopy(base)
    f6["test_evidence"]["checks"]["sbean_conformance_13_of_13"] = False
    f6["test_evidence"]["expires_utc"] = "2026-12-28T15:10:00Z"
    _rebind_test_evidence(f6["decision"], f6["test_evidence"])
    s6 = _eval("stage_0_static_website", f6)

    # 7. Stage 1 missing cgroups v2 isolation -> BLOCKED
    f7 = copy.deepcopy(base)
    f7["decision"]["stage"] = "stage_1_public_intake"
    for k in STAGE_CHECKS["stage_1_public_intake"]:
        if k not in _FORBIDDEN_SELF_CHECKS:
            f7["test_evidence"]["checks"][k] = True
    f7["test_evidence"]["checks"]["dedicated_non_runner_host_cgroups_v2"] = False
    _rebind_test_evidence(f7["decision"], f7["test_evidence"])
    s7 = _eval("stage_1_public_intake", f7)

    # 8. Stage 4 missing Stage 2 maturity AND autonomous_production_promotion_allowed=True -> BLOCKED
    f8 = copy.deepcopy(base)
    f8["decision"]["stage"] = "stage_4_optimiser_promotion"
    f8["test_evidence"]["autonomous_production_promotion_allowed"] = True
    f8["test_evidence"]["checks"]["research_archive_only"] = True
    _rebind_test_evidence(f8["decision"], f8["test_evidence"])
    s8 = _eval("stage_4_optimiser_promotion", f8)

    return {
        "banner": REHEARSAL_BANNER,
        "scenarios": {
            "1_valid_synthetic_stage0_rehearsal": {
                "decision": s1["decision"],
                "expected": "PASS",
                "ok": s1["decision"] == "PASS",
            },
            "2_missing_github_approval": {
                "decision": s2["decision"],
                "expected": "BLOCKED",
                "ok": s2["decision"] == "BLOCKED",
                "blockers": s2["blockers"],
            },
            "3_stale_commit_and_expired_decision": {
                "decision": s3["decision"],
                "expected": "BLOCKED",
                "ok": s3["decision"] == "BLOCKED",
                "blockers": s3["blockers"],
            },
            "4_inconsistent_eng_sha_snapshot_and_tampered_tar": {
                "decision": s4["decision"],
                "expected": "BLOCKED",
                "ok": s4["decision"] == "BLOCKED",
                "blockers": s4["blockers"],
            },
            "5_self_approval_dispatcher_bot_ai_unauthorised": {
                "decision": "BLOCKED" if s5_all_blocked else "UNEXPECTED_PASS",
                "expected": "BLOCKED",
                "ok": s5_all_blocked,
                "variants": unauth_variants,
            },
            "6_stale_or_failing_test_evidence": {
                "decision": s6["decision"],
                "expected": "BLOCKED",
                "ok": s6["decision"] == "BLOCKED",
                "blockers": s6["blockers"],
            },
            "7_stage1_missing_cgroups_v2_isolation": {
                "decision": s7["decision"],
                "expected": "BLOCKED",
                "ok": s7["decision"] == "BLOCKED",
                "blockers": s7["blockers"],
            },
            "8_stage4_missing_stage2_maturity_and_autonomous_promo_true": {
                "decision": s8["decision"],
                "expected": "BLOCKED",
                "ok": s8["decision"] == "BLOCKED",
                "blockers": s8["blockers"],
            },
        },
    }


def run_detached_release_lifecycle_demo() -> dict[str, Any]:
    """End-to-end offline demo of the detached release lifecycle (P0.4).

    Executes cleanly inside a temporary directory (zero external network/deploy):
    1. Candidate build (dist/, pure dist-manifest.json, deterministic artifact.tar,
       artifact-evidence.json, and structured SLSA v1 statement verification).
    2. Governed reviewer-registry.json + PR + 2 distinct-org approvals -> detached
       decision.json (outside commit S, zero circularity).
    3. test-evidence.json with all 6 mandatory Stage 0 checks.
    4. Full evaluate_release_readiness() -> PASS.
    5. Simulated offline publication checking final deployed artifact.tar SHA-256.
    6. Negative checks confirming BLOCKED on mismatched revision, untrusted
       workflow, revoked reviewer, missing mandatory check, and 1-byte tampered tar.
    """
    base = _build_baseline_fixture()
    reg = {
        "schema_version": REVIEWER_REGISTRY_SCHEMA_VERSION,
        "governance_policy": {
            "min_distinct_orgs": 2,
            "ai_or_bot_allowed": False,
            "self_approval_allowed": False,
            "require_reviewed_pr": True,
        },
        "reviewers": [
            {
                "github_login": "sec-human-alice",
                "github_user_id": 1001,
                "org_id": "org-security",
                "roles": ["security_approver", "reviewer"],
                "status": "active",
                "added_by_pr": 1,
                "revoked_utc": None,
            },
            {
                "github_login": "founder-human-bob",
                "github_user_id": 1002,
                "org_id": "org-founder",
                "roles": ["founder", "reviewer"],
                "status": "active",
                "added_by_pr": None,
                "revoked_utc": None,
            },
        ],
    }

    tar_sha = hashlib.sha256(base["artifact_tar_bytes"]).hexdigest()
    slsa_stmt = {
        "predicateType": "https://slsa.dev/provenance/v1",
        "subject": [{"name": "artifact.tar", "digest": {"sha256": tar_sha}}],
        "predicate": {
            "buildDefinition": {
                "externalParameters": {
                    "workflow": {
                        "repository": _REPO_NAME,
                        "path": TRUSTED_CANDIDATE_WORKFLOW,
                        "ref": _SITE_SHA,
                    }
                },
                "resolvedDependencies": [
                    {"uri": f"git+https://github.com/{_REPO_NAME}", "digest": {"gitCommit": _SITE_SHA}}
                ],
            },
            "runDetails": {
                "metadata": {
                    "invocationId": f"https://github.com/{_REPO_NAME}/actions/runs/{_CANDIDATE_RUN_ID}/attempts/1"
                }
            },
        },
    }
    slsa_ok = verify_attestation_statement(
        slsa_stmt,
        expected_repo=_REPO_NAME,
        expected_workflow_path=TRUSTED_CANDIDATE_WORKFLOW,
        expected_commit_sha=_SITE_SHA,
        expected_run_id=_CANDIDATE_RUN_ID,
        expected_digest=tar_sha,
    )

    with tempfile.TemporaryDirectory(prefix="rtz_lifecycle_") as td:
        tmp = Path(td)
        cand_dir = tmp / "candidate"
        deploy_dir = tmp / "deployed"
        cand_dir.mkdir()
        deploy_dir.mkdir()

        (cand_dir / "artifact.tar").write_bytes(base["artifact_tar_bytes"])
        (cand_dir / "dist-manifest.json").write_bytes(_canonical_bytes(base["artifact_manifest"]))
        (cand_dir / "artifact-evidence.json").write_bytes(_canonical_bytes(base["artifact_evidence"]))
        (cand_dir / "snapshot.json").write_bytes(base["snapshot_bytes"])
        (cand_dir / "decision.json").write_bytes(_canonical_bytes(base["decision"]))
        (cand_dir / "test-evidence.json").write_bytes(_canonical_bytes(base["test_evidence"]))
        (cand_dir / "reviewer-registry.json").write_bytes(_canonical_bytes(reg))

        def _run(fix: dict[str, Any], registry: dict[str, Any] = reg) -> dict[str, Any]:
            return evaluate_release_readiness(
                "stage_0_static_website",
                decision=fix["decision"],
                github_pr=fix["github_pr"],
                github_reviews=fix["github_reviews"],
                test_evidence=fix["test_evidence"],
                artifact_manifest=fix["artifact_manifest"],
                artifact_evidence=fix["artifact_evidence"],
                reviewer_registry=registry,
                snapshot_bytes=fix["snapshot_bytes"],
                artifact_tar_bytes=fix["artifact_tar_bytes"],
                dispatcher_login=fix["dispatcher_login"],
                now_utc=_NOW,
            )

        clean_res = _run(copy.deepcopy(base))
        deployed_sha = ""
        if clean_res["decision"] == "PASS" and slsa_ok["verified"]:
            src_tar = (cand_dir / "artifact.tar").read_bytes()
            (deploy_dir / "artifact.tar").write_bytes(src_tar)
            deployed_sha = hashlib.sha256((deploy_dir / "artifact.tar").read_bytes()).hexdigest()

        # Negative lifecycle checks.
        f_rev = copy.deepcopy(base)
        f_rev["github_pr"]["head"]["sha"] = "9" * 40
        res_mismatch_rev = _run(f_rev)

        bad_stmt = copy.deepcopy(slsa_stmt)
        bad_stmt["predicate"]["buildDefinition"]["externalParameters"]["workflow"]["path"] = ".github/workflows/evil.yml"
        slsa_untrusted = verify_attestation_statement(
            bad_stmt,
            expected_repo=_REPO_NAME,
            expected_workflow_path=TRUSTED_CANDIDATE_WORKFLOW,
            expected_commit_sha=_SITE_SHA,
            expected_run_id=_CANDIDATE_RUN_ID,
            expected_digest=tar_sha,
        )

        reg_revoked = copy.deepcopy(reg)
        reg_revoked["reviewers"][0]["status"] = "revoked"
        reg_revoked["reviewers"][0]["revoked_utc"] = "2026-12-28T15:15:00Z"
        res_revoked = _run(copy.deepcopy(base), registry=reg_revoked)

        f_miss_chk = copy.deepcopy(base)
        del f_miss_chk["test_evidence"]["checks"]["contract_drift_zero"]
        _rebind_test_evidence(f_miss_chk["decision"], f_miss_chk["test_evidence"])
        res_miss_chk = _run(f_miss_chk)

        f_tamper = copy.deepcopy(base)
        f_tamper["artifact_tar_bytes"] = f_tamper["artifact_tar_bytes"][:-1] + bytes(
            [f_tamper["artifact_tar_bytes"][-1] ^ 0x01]
        )
        res_tamper = _run(f_tamper)

    return {
        "banner": REHEARSAL_BANNER,
        "slsa_statement_verified": slsa_ok["verified"],
        "clean_decision": clean_res["decision"],
        "deployed_tar_matches_attested": (deployed_sha == tar_sha),
        "negative_checks": {
            "mismatched_revision": res_mismatch_rev["decision"],
            "untrusted_workflow_slsa": "BLOCKED" if not slsa_untrusted["verified"] else "UNEXPECTED_PASS",
            "revoked_reviewer": res_revoked["decision"],
            "missing_mandatory_check": res_miss_chk["decision"],
            "tampered_tar_1byte": res_tamper["decision"],
        },
        "all_ok": bool(
            slsa_ok["verified"]
            and clean_res["decision"] == "PASS"
            and deployed_sha == tar_sha
            and res_mismatch_rev["decision"] == "BLOCKED"
            and not slsa_untrusted["verified"]
            and res_revoked["decision"] == "BLOCKED"
            and res_miss_chk["decision"] == "BLOCKED"
            and res_tamper["decision"] == "BLOCKED"
        ),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m security.release_rehearsal",
        description="Run the 8-scenario offline synthetic release-gate rehearsal.",
    )
    parser.add_argument("--json", action="store_true", help="Emit structured JSON output")
    args = parser.parse_args(argv)

    result = run_all_rehearsals()
    all_ok = all(item["ok"] for item in result["scenarios"].values())
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(result["banner"])
        print("-" * 72)
        for name, item in result["scenarios"].items():
            mark = "OK" if item["ok"] else "FAIL"
            print(f"[{name}] {item['decision']} (expected={item['expected']}) -> {mark}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
