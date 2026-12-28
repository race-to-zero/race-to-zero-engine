# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Mandatory fail-closed security release gates for Race to Zero (Stages 0–4).

Security principle:
    Security supersedes velocity, deadlines, convenience, performance, and
    feature completeness. Independent security assurance has authority to BLOCK
    any stage.

    **AI review is NOT human security approval.** An independent AI security
    review (``ai_security_review_passed=True``) is surfaced as supporting
    evidence only and NEVER satisfies ``independent_human_security_approval``.
    No agent (or operator/org) may approve its own security-sensitive
    implementation. Unresolved critical or high findings cannot be accepted.
    Missing independent human review keeps affected functionality disabled.

Pure Python 3.12+ stdlib. Zero network calls, zero mutations, zero git calls.

CLI:
    python3 -m security.release_gates --stage all [--json] [--expect-blocked-stages <csv>]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

STAGES: tuple[str, ...] = (
    "stage_0_static_website",
    "stage_1_public_intake",
    "stage_2_competitive_race",
    "stage_3_gpu_benchmarking",
    "stage_4_optimiser_promotion",
)

_STAGE_0_CHECKS: tuple[str, ...] = (
    "verify_dist_clean",
    "zero_practice_routes",
    "helpers_byte_identical",
    "actions_all_sha_pinned",
    "contract_drift_zero",
    "sbean_conformance_13_of_13",
    "independent_security_assurance_signoff",
    "independent_human_security_approval",
    "founder_launch_approval",
)
_STAGE_1_CHECKS: tuple[str, ...] = _STAGE_0_CHECKS + (
    "invariants_15_of_15",
    "comms_safety_verified",
    "privacy_sanitizer_enabled",
    "fairness_caps_enabled",
    "independent_human_reviewer",
    "intake_paused_explicitly_reviewed",
)
_STAGE_2_CHECKS: tuple[str, ...] = _STAGE_1_CHECKS + (
    "maturity_level_4_plus",
    "frozen_baseline_verified",
    "lean_axioms_clean",
    "two_independent_human_reviewers",
)
_STAGE_3_CHECKS: tuple[str, ...] = _STAGE_2_CHECKS + (
    "dedicated_non_runner_host_cgroups_v2",
    "asymmetric_keyring_no_hmac",
    "calibration_and_emergency_stop_verified",
    "explicit_operator_gpu_unlock",
)
_STAGE_4_CHECKS: tuple[str, ...] = (
    "research_archive_only",
    "independent_security_assurance_signoff",
    "independent_human_security_approval",
    "two_independent_human_reviewers",
    "founder_launch_approval",
)

STAGE_CHECKS: Mapping[str, tuple[str, ...]] = {
    "stage_0_static_website": _STAGE_0_CHECKS,
    "stage_1_public_intake": _STAGE_1_CHECKS,
    "stage_2_competitive_race": _STAGE_2_CHECKS,
    "stage_3_gpu_benchmarking": _STAGE_3_CHECKS,
    "stage_4_optimiser_promotion": _STAGE_4_CHECKS,
}

_REQUIRED_HUMAN_REVIEWERS: Mapping[str, int] = {
    "stage_0_static_website": 0,
    "stage_1_public_intake": 1,
    "stage_2_competitive_race": 2,
    "stage_3_gpu_benchmarking": 2,
    "stage_4_optimiser_promotion": 2,
}

_USES_RE = re.compile(r"^\s*(?:-\s*)?uses:\s*([^\s#]+)", re.MULTILINE)
_SHA_PIN_RE = re.compile(r"@[0-9a-f]{40}$")
_FORBIDDEN_DIST_SUFFIXES: tuple[str, ...] = (".pem", ".key", ".sk", ".sqlite3", ".db", ".env")
_FORBIDDEN_DIST_NAMES: frozenset[str] = frozenset(
    {"agents.md", "claude.md", "security.md", "private_fixture.json", "keyring.private.json"}
)


def _norm(value: object) -> str | None:
    if isinstance(value, str) and value.strip():
        return value.strip().lower()
    return None


def _extract_ai_review_status(evidence: Mapping[str, Any]) -> str:
    if "ai_security_review_passed" in evidence:
        val = evidence.get("ai_security_review_passed")
        if val is True:
            return "passed"
        if val is False:
            return "failed"
    raw = evidence.get("ai_security_review_status")
    if isinstance(raw, str) and raw.strip():
        return raw.strip()
    return "not_run"


def _check_no_self_approval(evidence: Mapping[str, Any], blockers: list[str]) -> None:
    author_id = _norm(evidence.get("author_id"))
    author_op = _norm(evidence.get("author_operator_id"))
    author_org = _norm(evidence.get("author_org_id"))
    approver_id = _norm(evidence.get("security_approver_id"))
    approver_op = _norm(evidence.get("security_approver_operator_id"))
    approver_org = _norm(evidence.get("security_approver_org_id"))

    if author_id and approver_id and author_id == approver_id:
        blockers.append("self_approval_forbidden: author_id matches security_approver_id")
    if author_op and approver_op and author_op == approver_op:
        blockers.append("self_approval_forbidden: author_operator_id matches security_approver_operator_id")
    if author_org and approver_org and author_org == approver_org:
        blockers.append("self_approval_forbidden: author_org_id matches security_approver_org_id")

    reviewers = evidence.get("human_reviewers")
    if isinstance(reviewers, Sequence) and not isinstance(reviewers, (str, bytes)):
        for idx, rev in enumerate(reviewers):
            if not isinstance(rev, Mapping):
                continue
            r_id = _norm(rev.get("id"))
            r_op = _norm(rev.get("operator_id"))
            r_org = _norm(rev.get("org_id"))
            if author_id and r_id and r_id == author_id:
                blockers.append(f"self_approval_forbidden: human_reviewers[{idx}].id matches author_id")
            if author_op and r_op and r_op == author_op:
                blockers.append(f"self_approval_forbidden: human_reviewers[{idx}].operator_id matches author_operator_id")
            if author_org and r_org and r_org == author_org:
                blockers.append(f"self_approval_forbidden: human_reviewers[{idx}].org_id matches author_org_id")


def _check_findings(evidence: Mapping[str, Any], blockers: list[str]) -> None:
    findings = evidence.get("findings")
    if findings is None:
        return
    if not isinstance(findings, Sequence) or isinstance(findings, (str, bytes)):
        blockers.append("invalid_findings_evidence: findings must be a sequence")
        return
    for idx, f in enumerate(findings):
        if not isinstance(f, Mapping):
            blockers.append(f"invalid_findings_evidence: findings[{idx}] must be a mapping")
            continue
        sev = str(f.get("severity", "")).strip().lower()
        resolved = f.get("resolved") is True
        if sev in ("critical", "high") and not resolved:
            fid = str(f.get("id", f"index:{idx}"))
            blockers.append(f"unresolved_critical_or_high_finding: {fid} (severity={sev})")


def _check_human_security_approval(evidence: Mapping[str, Any], blockers: list[str]) -> int:
    """Enforce explicit human security approval on ALL stages (AI review never suffices)."""
    checks = evidence.get("checks") if isinstance(evidence.get("checks"), Mapping) else {}
    approver_id = _norm(evidence.get("security_approver_id"))
    is_human = evidence.get("security_approver_is_human") is True
    check_ok = checks.get("independent_human_security_approval") is True

    author_id = _norm(evidence.get("author_id"))
    author_op = _norm(evidence.get("author_operator_id"))
    author_org = _norm(evidence.get("author_org_id"))
    approver_op = _norm(evidence.get("security_approver_operator_id"))
    approver_org = _norm(evidence.get("security_approver_org_id"))

    distinct_from_author = (
        bool(approver_id)
        and (not author_id or approver_id != author_id)
        and (not author_op or not approver_op or approver_op != author_op)
        and (not author_org or not approver_org or approver_org != author_org)
    )

    if check_ok and is_human and distinct_from_author:
        return 1

    # Always emit explicit blocker when human security approval is missing/AI-only.
    blockers.append(
        "independent_human_security_approval_required: "
        "AI security review alone never satisfies independent human security approval"
    )
    return 0


def _check_independent_reviewers(stage: str, evidence: Mapping[str, Any], blockers: list[str]) -> None:
    checks = evidence.get("checks") if isinstance(evidence.get("checks"), Mapping) else {}
    if checks.get("independent_security_assurance_signoff") is True:
        approver_id = _norm(evidence.get("security_approver_id"))
        if not approver_id:
            blockers.append(
                "independent_human_review_required: missing security_approver_id for security assurance sign-off"
            )
        if evidence.get("security_approver_is_human") is not True:
            blockers.append(
                "independent_human_security_approval_required: security_approver_is_human must be True"
            )

    required_count = _REQUIRED_HUMAN_REVIEWERS[stage]
    if required_count == 0:
        return

    reviewers = evidence.get("human_reviewers")
    if not isinstance(reviewers, Sequence) or isinstance(reviewers, (str, bytes)):
        blockers.append(
            f"independent_human_review_required: stage {stage} requires {required_count} distinct human reviewer(s)"
        )
        return

    distinct_ids: set[str] = set()
    distinct_ops: set[str] = set()
    distinct_orgs: set[str] = set()
    qualifying = 0
    for rev in reviewers:
        if not isinstance(rev, Mapping):
            continue
        if rev.get("is_human") is not True:
            continue
        r_id = _norm(rev.get("id"))
        r_op = _norm(rev.get("operator_id"))
        r_org = _norm(rev.get("org_id"))
        if not r_id:
            continue
        if r_id in distinct_ids or (r_op and r_op in distinct_ops) or (r_org and r_org in distinct_orgs):
            continue
        distinct_ids.add(r_id)
        if r_op:
            distinct_ops.add(r_op)
        if r_org:
            distinct_orgs.add(r_org)
        qualifying += 1

    if qualifying < required_count:
        blockers.append(
            f"independent_human_review_required: found {qualifying}/{required_count} "
            "distinct independent human reviewer(s)"
        )


def evaluate_release_gate(stage: str, evidence: Mapping[str, Any] | None) -> dict[str, Any]:
    """Evaluate one mandatory release gate stage. Strictly fails closed."""
    if stage not in STAGE_CHECKS:
        raise ValueError(f"Unknown release gate stage {stage!r}; expected one of {STAGES}")

    if not isinstance(evidence, Mapping):
        return {
            "stage": stage,
            "status": "BLOCKED",
            "decision": "BLOCKED",
            "allowed": False,
            "functionality_state": "disabled",
            "ai_security_review_status": "not_run",
            "independent_human_security_approvals": 0,
            "blockers": ["missing_or_invalid_evidence", "independent_human_security_approval_required"],
            "passed_checks": [],
            "failed_checks": [],
            "missing_checks": list(STAGE_CHECKS[stage]),
            "note": "Fail closed: evidence mapping is required.",
        }

    blockers: list[str] = []
    passed_checks: list[str] = []
    failed_checks: list[str] = []
    missing_checks: list[str] = []

    ai_review_status = _extract_ai_review_status(evidence)

    checks = evidence.get("checks")
    if not isinstance(checks, Mapping):
        checks = {}
        blockers.append("missing_checks_mapping")

    # Universal hard invariants (apply to every stage).
    _check_no_self_approval(evidence, blockers)
    _check_findings(evidence, blockers)
    human_sec_approvals = _check_human_security_approval(evidence, blockers)
    _check_independent_reviewers(stage, evidence, blockers)

    # Stage 4 hard invariant: autonomous production self-promotion is ALWAYS BLOCKED.
    if stage == "stage_4_optimiser_promotion":
        if evidence.get("autonomous_production_promotion_allowed") is not False:
            blockers.append(
                "autonomous_production_promotion_forbidden: "
                "autonomous_production_promotion_allowed must be explicitly False (research archive only)"
            )

    for check_name in STAGE_CHECKS[stage]:
        if check_name not in checks or checks[check_name] is None:
            missing_checks.append(check_name)
        elif checks[check_name] is True:
            passed_checks.append(check_name)
        else:
            failed_checks.append(check_name)

    if missing_checks:
        blockers.append(f"missing_required_checks: {missing_checks}")
    if failed_checks:
        blockers.append(f"failed_required_checks: {failed_checks}")

    dedup_blockers = list(dict.fromkeys(blockers))
    allowed = len(dedup_blockers) == 0
    verdict = "PASS" if allowed else "BLOCKED"
    return {
        "stage": stage,
        "status": verdict,
        "decision": verdict,
        "allowed": allowed,
        "functionality_state": "eligible" if allowed else "disabled",
        "ai_security_review_status": ai_review_status,
        "independent_human_security_approvals": human_sec_approvals,
        "blockers": dedup_blockers,
        "passed_checks": passed_checks,
        "failed_checks": failed_checks,
        "missing_checks": missing_checks,
        "note": (
            "All mandatory stage gates satisfied."
            if allowed
            else "Blocked fail-closed: affected functionality MUST remain disabled."
        ),
    }


def _check_workflows_sha_pinned(workflow_dirs: Sequence[Path]) -> tuple[bool | None, str]:
    found_any = False
    unpinned: list[str] = []
    for wf_dir in workflow_dirs:
        if not wf_dir.is_dir():
            continue
        for wf in sorted(wf_dir.glob("*.y*ml")):
            found_any = True
            text = wf.read_text(encoding="utf-8")
            for match in _USES_RE.finditer(text):
                ref = match.group(1)
                if ref.startswith("./"):
                    continue
                if not _SHA_PIN_RE.search(ref):
                    unpinned.append(f"{wf.name}:{ref}")
    if not found_any:
        return None, "no workflow files found"
    if unpinned:
        return False, f"unpinned action refs: {unpinned}"
    return True, "all external workflow actions pinned to 40-char SHA"


def _check_dist_clean(site_root: Path) -> tuple[bool | None, str]:
    dist = site_root / "dist"
    if not dist.is_dir():
        return None, f"dist directory absent: {dist}"
    leaks: list[str] = []
    for path in dist.rglob("*"):
        if not path.is_file():
            continue
        name_l = path.name.lower()
        if name_l in _FORBIDDEN_DIST_NAMES or any(name_l.endswith(s) for s in _FORBIDDEN_DIST_SUFFIXES):
            leaks.append(str(path.relative_to(dist)))
    if leaks:
        return False, f"forbidden file(s) in dist/: {leaks}"
    if not (dist / "index.html").is_file():
        return False, "dist/index.html missing"
    return True, "dist/ present with no forbidden key/db/instruction leaks"


def _check_zero_practice_routes(site_root: Path) -> tuple[bool | None, str]:
    dist = site_root / "dist"
    if not dist.is_dir():
        return None, "dist directory absent"
    hits = [str(p.relative_to(dist)) for p in dist.rglob("*practice*") if p.exists()]
    if hits:
        return False, f"practice route(s) present in dist/: {hits}"
    return True, "no practice routes in dist/"


def _check_helpers_byte_identical(handoff_root: Path, site_root: Path) -> tuple[bool | None, str]:
    dist = site_root / "dist"
    if not dist.is_dir():
        return None, "dist directory absent"
    for helper in ("join.txt", "join.sh"):
        ref = handoff_root / helper
        out = dist / helper
        if not ref.is_file() or not out.is_file():
            return None, f"missing {helper} reference or dist copy"
        if ref.read_bytes() != out.read_bytes():
            return False, f"{helper} bytes differ from reviewed handoff copy"
    return True, "join.txt and join.sh match reviewed handoff bytes exactly"


def audit_current_repo_gates(
    repo_root: Path | str | None = None,
    site_root: Path | str | None = None,
) -> dict[str, Any]:
    """Read-only live audit of current Race to Zero repositories against Stages 0–4.

    Never fabricates test results, human approvals, or operator unlocks.
    """
    eng_root = Path(repo_root) if repo_root is not None else Path(__file__).resolve().parent.parent
    web_root = Path(site_root) if site_root is not None else eng_root.parent / "race-to-zero.github.io"
    handoff_root = eng_root.parent.parent  # /data/RaceToZero

    dist_ok, dist_note = _check_dist_clean(web_root)
    no_prac_ok, no_prac_note = _check_zero_practice_routes(web_root)
    helpers_ok, helpers_note = _check_helpers_byte_identical(handoff_root, web_root)
    pins_ok, pins_note = _check_workflows_sha_pinned(
        (eng_root / ".github" / "workflows", web_root / ".github" / "workflows")
    )

    snapshot_path = eng_root / "snapshots" / "public" / "snapshot.json"
    snap_info: dict[str, Any] = {"present": snapshot_path.is_file()}
    contract_drift_zero: bool | None = None
    if snapshot_path.is_file():
        snap = json.loads(snapshot_path.read_text(encoding="utf-8"))
        open_races = snap.get("open_races", [])
        intake_paused = snap.get("intake_paused")
        snap_info.update(
            {
                "fixture_mode": snap.get("fixture_mode"),
                "open_races_count": len(open_races) if isinstance(open_races, list) else None,
                "intake_paused": intake_paused,
            }
        )
        if snap.get("fixture_mode") == "production" and open_races == [] and intake_paused is True:
            contract_drift_zero = True
        else:
            contract_drift_zero = False

    comms_ok = (eng_root / "comms" / "bridge.py").is_file() and (eng_root / "comms" / "sanitizer.py").is_file()
    privacy_ok = (eng_root / "security" / "privacy.py").is_file()
    fairness_ok = (eng_root / "security" / "fairness.py").is_file()
    ai_review_doc_present = (eng_root / "docs" / "SBEAN_SECURITY_REVIEW.md").is_file()

    asym_no_hmac: bool | None = None
    dispatch_disabled: bool | None = None
    try:
        from bench import DEFAULT_DISPATCH_ENABLED, FORBIDDEN_FEDERATED_SCHEMES

        dispatch_disabled = DEFAULT_DISPATCH_ENABLED is False
        asym_no_hmac = "hmac-sha256" in FORBIDDEN_FEDERATED_SCHEMES and dispatch_disabled
    except Exception:
        asym_no_hmac = False

    live_checks: dict[str, bool | None] = {
        "verify_dist_clean": dist_ok,
        "zero_practice_routes": no_prac_ok,
        "helpers_byte_identical": helpers_ok,
        "actions_all_sha_pinned": pins_ok,
        "contract_drift_zero": contract_drift_zero,
        # Test-suite results are not fabricated inside a fast read-only audit:
        "sbean_conformance_13_of_13": None,
        "invariants_15_of_15": None,
        "comms_safety_verified": comms_ok,
        "privacy_sanitizer_enabled": privacy_ok,
        "fairness_caps_enabled": fairness_ok,
        "maturity_level_4_plus": None,
        "frozen_baseline_verified": None,
        "lean_axioms_clean": None,
        "asymmetric_keyring_no_hmac": asym_no_hmac,
        "calibration_and_emergency_stop_verified": None,
        # Human/hardware approvals remain strictly False until genuinely completed:
        "independent_security_assurance_signoff": False,
        "independent_human_security_approval": False,
        "founder_launch_approval": False,
        "independent_human_reviewer": False,
        "intake_paused_explicitly_reviewed": False,
        "two_independent_human_reviewers": False,
        "dedicated_non_runner_host_cgroups_v2": False,
        "explicit_operator_gpu_unlock": False,
        "research_archive_only": True,
    }

    evidence: dict[str, Any] = {
        "ai_security_review_status": (
            "document_present_non_authoritative" if ai_review_doc_present else "not_run"
        ),
        "checks": live_checks,
        "findings": [],
        "human_reviewers": [],
        "autonomous_production_promotion_allowed": False,
    }

    stage_results = {stage: evaluate_release_gate(stage, evidence) for stage in STAGES}
    return {
        "repo_root": str(eng_root),
        "site_root": str(web_root),
        "snapshot": snap_info,
        "gpu_default_dispatch_disabled": dispatch_disabled,
        "autonomous_production_promotion_allowed": False,
        "ai_security_review_status": evidence["ai_security_review_status"],
        "independent_human_security_approvals": 0,
        "observations": {
            "verify_dist_clean": dist_note,
            "zero_practice_routes": no_prac_note,
            "helpers_byte_identical": helpers_note,
            "actions_all_sha_pinned": pins_note,
        },
        "stages": stage_results,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m security.release_gates",
        description="Read-only audit of mandatory Race to Zero security release gates (Stages 0–4).",
    )
    parser.add_argument(
        "--stage",
        choices=("all",) + STAGES,
        default="all",
        help="Stage to inspect (default: all)",
    )
    parser.add_argument(
        "--expect-blocked-stages",
        default="",
        help="Comma-separated stage names that CI requires to remain BLOCKED (exits 1 if any is not BLOCKED).",
    )
    parser.add_argument("--json", action="store_true", help="Emit structured JSON output")
    args = parser.parse_args(argv)

    expect_blocked: list[str] = []
    if args.expect_blocked_stages.strip():
        for raw_name in args.expect_blocked_stages.split(","):
            name = raw_name.strip()
            if not name:
                continue
            if name not in STAGES:
                parser.error(f"Unknown stage in --expect-blocked-stages: {name!r}")
            expect_blocked.append(name)

    audit = audit_current_repo_gates()
    selected = audit["stages"] if args.stage == "all" else {args.stage: audit["stages"][args.stage]}

    unexpected_open = [
        name
        for name in expect_blocked
        if audit["stages"][name]["status"] != "BLOCKED" or audit["stages"][name]["allowed"] is not False
    ]

    if args.json:
        payload = {
            **audit,
            "stages": selected,
            "expected_blocked_check": {
                "requested": expect_blocked,
                "unexpectedly_open": unexpected_open,
                "passed": len(unexpected_open) == 0,
            },
        }
        print(json.dumps(payload, indent=2))
    else:
        print("Race to Zero — Mandatory Security Release Gates (Read-Only Live Audit)")
        print(f"Snapshot: {audit['snapshot']}")
        print(f"GPU default dispatch disabled: {audit['gpu_default_dispatch_disabled']}")
        print(f"Autonomous production optimiser promotion allowed: {audit['autonomous_production_promotion_allowed']}")
        print(f"AI security review status (non-authoritative): {audit['ai_security_review_status']}")
        print(f"Independent human security approvals: {audit['independent_human_security_approvals']}")
        print("-" * 72)
        for stage, res in selected.items():
            print(
                f"[{stage}] {res['decision']} (functionality={res['functionality_state']}) "
                f"passed={len(res['passed_checks'])} failed={len(res['failed_checks'])} missing={len(res['missing_checks'])}"
            )
            for b in res["blockers"]:
                print(f"  - BLOCKED: {b}")
        if expect_blocked:
            if unexpected_open:
                print(f"ERROR: expected BLOCKED stage(s) unexpectedly open: {unexpected_open}")
            else:
                print(f"OK: confirmed all expected BLOCKED stage(s) remain disabled: {expect_blocked}")

    return 1 if unexpected_open else 0


if __name__ == "__main__":
    raise SystemExit(main())
