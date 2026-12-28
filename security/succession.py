# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Machine-checkable multi-maintainer governance and succession engine.

Pure Python 3.12+ stdlib. Zero network calls, zero mutations to
``security/reviewers.json``.

Hard invariant:
    NO succession or emergency action may ever skip Lean proofs, accept
    unverified work records, disable axiom checks, enable autonomous
    production promotion, or self-approve governance changes.
"""

from __future__ import annotations

from datetime import datetime, timezone
from typing import Any, Mapping, Sequence

TARGET_MIN_STEWARDS = 3
TARGET_QUORUM_APPROVALS = 2
TARGET_MIN_ORG_OWNERS = 2
SEPARATED_ROLES: frozenset[str] = frozenset({
    "security_reviewer",
    "maintainer",
    "release_operator",
    "transparency_witness",
    "org_owner",
})
SUCCESSION_SCENARIOS: tuple[str, ...] = (
    "permanent_founder_absence",
    "compromised_founder_credentials",
    "signing_key_loss_or_compromise",
    "revoked_or_unavailable_maintainer",
    "governance_dispute",
    "expired_reviewer_registry",
    "canonical_github_org_loss",
)
_FORBIDDEN_BYPASS_FLAGS: frozenset[str] = frozenset({
    "skip_lean_proofs",
    "accept_unverified_records",
    "disable_axiom_checks",
    "allow_self_approval",
    "enable_autonomous_production_promotion",
    "bypass_quorum",
})


class SuccessionError(ValueError):
    """Raised when a succession or emergency governance action violates invariants."""


def _parse_utc(value: Any) -> datetime | None:
    if not isinstance(value, str) or not value.endswith("Z"):
        return None
    try:
        return datetime.fromisoformat(value[:-1] + "+00:00").astimezone(timezone.utc)
    except ValueError:
        return None


def _norm(value: Any) -> str:
    return value.strip().lower() if isinstance(value, str) else ""


def assert_succession_cannot_bypass_verification(action: Mapping[str, Any] | None) -> None:
    """Hard invariant: reject any succession/emergency action weakening verification."""
    if not isinstance(action, Mapping):
        raise SuccessionError("Succession action must be a mapping.")
    for flag in _FORBIDDEN_BYPASS_FLAGS:
        if action.get(flag) is True:
            raise SuccessionError(
                f"succession_cannot_bypass_verification: forbidden flag {flag}=True"
            )
    if action.get("self_approved") is True:
        raise SuccessionError(
            "succession_cannot_bypass_verification: self-approved governance change forbidden"
        )
    if action.get("autonomous_production_promotion_allowed") is True:
        raise SuccessionError(
            "succession_cannot_bypass_verification: autonomous production promotion forbidden"
        )


def evaluate_registry_maturity(
    registry: Mapping[str, Any],
    *,
    now_utc: datetime | str | None = None,
) -> dict[str, Any]:
    """Honestly evaluate whether a reviewer registry meets target multi-maintainer governance."""
    now_dt = (
        datetime.now(timezone.utc)
        if now_utc is None
        else (now_utc.astimezone(timezone.utc) if isinstance(now_utc, datetime) else (_parse_utc(now_utc) or datetime.now(timezone.utc)))
    )
    policy = registry.get("governance_policy") if isinstance(registry.get("governance_policy"), Mapping) else {}
    policy_mode = policy.get("stage_0_policy_mode")

    reg_exp = _parse_utc(registry.get("expires_utc"))
    registry_expired = reg_exp is not None and now_dt >= reg_exp

    reviewers = registry.get("reviewers") if isinstance(registry.get("reviewers"), Sequence) else ()
    active: list[Mapping[str, Any]] = []
    for entry in reviewers:
        if not isinstance(entry, Mapping):
            continue
        if entry.get("status") != "active" or entry.get("revoked_utc") is not None:
            continue
        e_exp = entry.get("expires_utc")
        if e_exp is not None:
            edt = _parse_utc(e_exp)
            if edt is None or now_dt >= edt:
                continue
        active.append(entry)

    distinct_users = {int(r["github_user_id"]) for r in active if isinstance(r.get("github_user_id"), int)}
    distinct_orgs = {_norm(r.get("org_id")) for r in active if _norm(r.get("org_id"))}
    distinct_ops = {_norm(r.get("operator_id")) for r in active if _norm(r.get("operator_id"))}

    sec_revs = [
        r for r in active
        if isinstance(r.get("roles"), list) and "security_reviewer" in r["roles"]
    ]
    org_owners = [
        r for r in active
        if isinstance(r.get("roles"), list) and "org_owner" in r["roles"]
    ]
    hw_mfa_all = bool(active) and all(r.get("hardware_mfa_verified") is True for r in active)

    gaps: list[str] = []
    if registry_expired:
        gaps.append("reviewer_registry_expired")
    if policy_mode != "multi_maintainer_quorum":
        gaps.append(f"policy_mode_not_multi_maintainer:{policy_mode!r}")
    if len(distinct_users) < TARGET_MIN_STEWARDS:
        gaps.append(f"stewards_below_target:{len(distinct_users)}/{TARGET_MIN_STEWARDS}")
    if len(distinct_orgs) < TARGET_MIN_STEWARDS:
        gaps.append(f"distinct_orgs_below_target:{len(distinct_orgs)}/{TARGET_MIN_STEWARDS}")
    if len(sec_revs) < 1:
        gaps.append("no_independent_security_reviewer")
    if len(org_owners) < TARGET_MIN_ORG_OWNERS:
        gaps.append(f"org_owners_below_target:{len(org_owners)}/{TARGET_MIN_ORG_OWNERS}")
    if not hw_mfa_all:
        gaps.append("hardware_mfa_not_recorded_for_all_stewards")

    return {
        "policy_mode": policy_mode,
        "registry_expired": registry_expired,
        "meets_target_multi_maintainer": len(gaps) == 0,
        "steward_count": len(distinct_users),
        "distinct_orgs": len(distinct_orgs),
        "distinct_operators": len(distinct_ops),
        "independent_security_reviewers": len(sec_revs),
        "org_owners_verified": len(org_owners),
        "hardware_mfa_enforced": hw_mfa_all,
        "target_min_stewards": TARGET_MIN_STEWARDS,
        "target_quorum_approvals": TARGET_QUORUM_APPROVALS,
        "target_min_org_owners": TARGET_MIN_ORG_OWNERS,
        "gaps": gaps,
    }


def evaluate_steward_quorum(
    stewards: Sequence[Mapping[str, Any]],
    approvals: Sequence[Mapping[str, Any]],
    *,
    action: Mapping[str, Any] | None = None,
    initiator_id: int | None = None,
    required_role: str | None = None,
    min_stewards: int = TARGET_MIN_STEWARDS,
    quorum_approvals: int = TARGET_QUORUM_APPROVALS,
    require_hardware_mfa: bool = True,
    require_role_separation: bool = True,
) -> dict[str, Any]:
    """Verify multi-maintainer quorum (default 2-of-3, distinct org/operator, hardware MFA)."""
    blockers: list[str] = []
    if action is not None:
        try:
            assert_succession_cannot_bypass_verification(action)
        except SuccessionError as exc:
            blockers.append(str(exc))

    active_by_id: dict[int, Mapping[str, Any]] = {}
    for s in stewards:
        if not isinstance(s, Mapping):
            continue
        uid = s.get("github_user_id")
        if not isinstance(uid, int) or isinstance(uid, bool) or uid <= 0:
            continue
        if s.get("status") != "active" or s.get("revoked_utc") is not None:
            continue
        active_by_id[uid] = s

    if len(active_by_id) < min_stewards:
        blockers.append(f"insufficient_active_stewards:{len(active_by_id)}/{min_stewards}")

    # Enforce separated roles if requested: no single steward may combine conflicting governance roles.
    if require_role_separation:
        _conflicting_pairs = (
            ("security_reviewer", "release_operator"),
            ("security_reviewer", "transparency_witness"),
            ("org_owner", "transparency_witness"),
        )
        for uid, s in active_by_id.items():
            roles = set(s.get("roles", ()))
            for r_a, r_b in _conflicting_pairs:
                if r_a in roles and r_b in roles:
                    blockers.append(f"role_separation_violation:{uid}:{r_a}+{r_b}")

    qualifying: list[dict[str, Any]] = []
    rejected: list[dict[str, Any]] = []
    seen_ids: set[int] = set()
    seen_orgs: set[str] = set()
    seen_ops: set[str] = set()

    for app in approvals:
        if not isinstance(app, Mapping):
            rejected.append({"reason": "malformed_approval"})
            continue
        uid = app.get("github_user_id")
        if not isinstance(uid, int) or isinstance(uid, bool):
            rejected.append({"reason": "invalid_user_id"})
            continue
        if app.get("approved") is not True:
            rejected.append({"github_user_id": uid, "reason": "not_approved"})
            continue
        if initiator_id is not None and uid == initiator_id:
            rejected.append({"github_user_id": uid, "reason": "self_approval_forbidden"})
            continue
        steward = active_by_id.get(uid)
        if steward is None:
            rejected.append({"github_user_id": uid, "reason": "inactive_or_unknown_steward"})
            continue
        if steward.get("is_bot") is True or app.get("is_bot") is True:
            rejected.append({"github_user_id": uid, "reason": "bot_not_allowed"})
            continue
        if require_hardware_mfa and steward.get("hardware_mfa_verified") is not True:
            rejected.append({"github_user_id": uid, "reason": "hardware_mfa_required"})
            continue
        org_n = _norm(steward.get("org_id"))
        op_n = _norm(steward.get("operator_id"))
        if not org_n or not op_n:
            rejected.append({"github_user_id": uid, "reason": "missing_org_or_operator_id"})
            continue
        if uid in seen_ids or org_n in seen_orgs or op_n in seen_ops:
            rejected.append({"github_user_id": uid, "reason": "duplicate_user_org_or_operator"})
            continue
        roles = set(steward.get("roles", ()))
        if required_role is not None and required_role not in roles:
            rejected.append({"github_user_id": uid, "reason": f"missing_required_role:{required_role}"})
            continue
        seen_ids.add(uid)
        seen_orgs.add(org_n)
        seen_ops.add(op_n)
        qualifying.append({
            "github_user_id": uid,
            "org_id": steward["org_id"],
            "operator_id": steward["operator_id"],
            "roles": sorted(roles),
        })

    if len(qualifying) < quorum_approvals:
        blockers.append(f"quorum_not_met:{len(qualifying)}/{quorum_approvals}")

    allowed = len(blockers) == 0
    return {
        "allowed": allowed,
        "status": "APPROVED" if allowed else "BLOCKED",
        "qualifying_approvals": qualifying,
        "qualifying_count": len(qualifying),
        "required_quorum": quorum_approvals,
        "rejected_approvals": rejected,
        "blockers": list(dict.fromkeys(blockers)),
    }


def evaluate_succession_scenario(
    scenario_id: str,
    state: Mapping[str, Any],
) -> dict[str, Any]:
    """Evaluate any of the 7 mandatory governance & succession scenarios (fail-closed)."""
    if scenario_id not in SUCCESSION_SCENARIOS:
        raise SuccessionError(f"Unknown succession scenario {scenario_id!r}; expected one of {SUCCESSION_SCENARIOS}")

    action = state.get("action") if isinstance(state.get("action"), Mapping) else {}
    try:
        assert_succession_cannot_bypass_verification(action)
    except SuccessionError as exc:
        return {
            "scenario_id": scenario_id,
            "allowed": False,
            "status": "BLOCKED",
            "posture": "verification_preserved",
            "blockers": [str(exc)],
        }

    stewards = state.get("stewards", ())
    approvals = state.get("approvals", ())

    if scenario_id == "permanent_founder_absence":
        non_founder_stewards = [
            s for s in stewards
            if isinstance(s, Mapping) and s.get("is_founder") is not True
        ]
        q = evaluate_steward_quorum(
            non_founder_stewards,
            approvals,
            action=action,
            initiator_id=state.get("initiator_id"),
            min_stewards=2,
            quorum_approvals=TARGET_QUORUM_APPROVALS,
        )
        return {
            "scenario_id": scenario_id,
            "allowed": q["allowed"],
            "status": "TRANSFERRED" if q["allowed"] else "BLOCKED",
            "posture": "multi_maintainer_continuity" if q["allowed"] else "frozen_pending_quorum",
            "quorum": q,
            "blockers": q["blockers"],
        }

    if scenario_id == "compromised_founder_credentials":
        op = str(action.get("operation", "pause")).strip()
        if op in ("pause", "revoke_founder_credentials"):
            # Unilateral fail-closed freeze permitted by any active security_reviewer or org_owner with MFA.
            authorized_freezer = False
            for app in approvals:
                if not isinstance(app, Mapping) or app.get("approved") is not True:
                    continue
                uid = app.get("github_user_id")
                for s in stewards:
                    if (
                        isinstance(s, Mapping)
                        and s.get("github_user_id") == uid
                        and s.get("status") == "active"
                        and s.get("revoked_utc") is None
                        and s.get("is_founder") is not True
                        and s.get("hardware_mfa_verified") is True
                        and bool(set(s.get("roles", ())) & {"security_reviewer", "org_owner"})
                    ):
                        authorized_freezer = True
                        break
            return {
                "scenario_id": scenario_id,
                "allowed": authorized_freezer,
                "status": "FROZEN_SAFE" if authorized_freezer else "BLOCKED",
                "posture": "unilateral_emergency_freeze",
                "blockers": [] if authorized_freezer else ["authorized_security_reviewer_or_org_owner_required"],
            }
        # Resuming or replacing credentials requires full 2-of-3 non-founder quorum.
        non_founder = [s for s in stewards if isinstance(s, Mapping) and s.get("is_founder") is not True]
        q = evaluate_steward_quorum(non_founder, approvals, action=action, min_stewards=2, quorum_approvals=2)
        return {
            "scenario_id": scenario_id,
            "allowed": q["allowed"],
            "status": "RECOVERED" if q["allowed"] else "BLOCKED",
            "posture": "quorum_required_to_resume",
            "quorum": q,
            "blockers": q["blockers"],
        }

    if scenario_id == "signing_key_loss_or_compromise":
        blockers: list[str] = []
        if state.get("old_key_revoked") is not True:
            blockers.append("old_key_must_be_revoked_append_only")
        if state.get("history_resigned") is True:
            blockers.append("resigning_historical_events_forbidden")
        if state.get("witness_attested") is not True:
            blockers.append("independent_witness_attestation_required_for_rotation")
        q = evaluate_steward_quorum(stewards, approvals, action=action)
        blockers.extend(q["blockers"])
        ok = len(blockers) == 0
        return {
            "scenario_id": scenario_id,
            "allowed": ok,
            "status": "KEY_ROTATED" if ok else "BLOCKED",
            "posture": "append_only_key_rotation",
            "quorum": q,
            "blockers": list(dict.fromkeys(blockers)),
        }

    if scenario_id == "revoked_or_unavailable_maintainer":
        q = evaluate_steward_quorum(stewards, approvals, action=action, min_stewards=TARGET_MIN_STEWARDS, quorum_approvals=TARGET_QUORUM_APPROVALS)
        # Do not silently lower quorum when remaining stewards drop below threshold.
        return {
            "scenario_id": scenario_id,
            "allowed": q["allowed"],
            "status": "CONTINUES" if q["allowed"] else "FROZEN_BELOW_QUORUM",
            "posture": "quorum_threshold_preserved",
            "quorum": q,
            "blockers": q["blockers"],
        }

    if scenario_id == "governance_dispute":
        q = evaluate_steward_quorum(
            stewards,
            approvals,
            action=action,
            initiator_id=state.get("initiator_id"),
            min_stewards=TARGET_MIN_STEWARDS,
            quorum_approvals=TARGET_QUORUM_APPROVALS,
        )
        # Existing frozen specs continue verification regardless of dispute status.
        return {
            "scenario_id": scenario_id,
            "allowed": q["allowed"],
            "status": "RESOLVED" if q["allowed"] else "FROZEN_DISPUTE",
            "posture": "existing_frozen_specs_unaffected",
            "quorum": q,
            "blockers": q["blockers"],
        }

    if scenario_id == "expired_reviewer_registry":
        if state.get("registry_expired") is True:
            return {
                "scenario_id": scenario_id,
                "allowed": False,
                "status": "BLOCKED",
                "posture": "fail_closed_until_reviewed_renewal",
                "blockers": ["reviewer_registry_expired_no_privileged_approvals"],
            }
        q = evaluate_steward_quorum(stewards, approvals, action=action, min_stewards=2, quorum_approvals=2)
        return {
            "scenario_id": scenario_id,
            "allowed": q["allowed"],
            "status": "RENEWED" if q["allowed"] else "BLOCKED",
            "posture": "reviewed_pr_renewal",
            "quorum": q,
            "blockers": q["blockers"],
        }

    # canonical_github_org_loss
    blockers = []
    if state.get("continuity_manifest_signed_by_offline_keys") is not True:
        blockers.append("offline_signed_continuity_manifest_required")
    if state.get("new_org_verified_out_of_band") is not True:
        blockers.append("new_org_must_be_verified_out_of_band")
    q = evaluate_steward_quorum(stewards, approvals, action=action, min_stewards=2, quorum_approvals=2)
    blockers.extend(q["blockers"])
    ok = len(blockers) == 0
    return {
        "scenario_id": scenario_id,
        "allowed": ok,
        "status": "MIGRATED" if ok else "BLOCKED",
        "posture": "no_auto_trust_transfer",
        "quorum": q,
        "blockers": list(dict.fromkeys(blockers)),
    }
