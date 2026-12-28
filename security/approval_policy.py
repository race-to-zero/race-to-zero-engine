# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Enforceable 14-operation approval policy loader and cross-artifact checks.

Pure Python 3.12+ stdlib. Zero network calls, zero mutations.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Mapping

from challenges.registry.validator import ValidationError, validate_against_schema

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_APPROVAL_POLICY_PATH = REPO_ROOT / "security" / "approval_policy.json"
DEFAULT_APPROVAL_POLICY_SCHEMA_PATH = REPO_ROOT / "challenges" / "schemas" / "approval-policy.schema.json"
APPROVAL_POLICY_SCHEMA_VERSION = "rtz-approval-policy-v1"
GOVERNANCE_MODES: tuple[str, ...] = (
    "bootstrap_founder_governed",
    "established_decentralised",
)
DEFAULT_BOOTSTRAP_GOVERNANCE_MODE = "bootstrap_founder_governed"
TARGET_GOVERNANCE_MODE = "established_decentralised"

TECHNICAL_SECURITY_PREREQUISITES: tuple[str, ...] = (
    "formal_verification_and_lean_axiom_audit",
    "contract_binding_and_independent_cost_recomputation",
    "declarative_only_submissions_zero_contributor_code",
    "resource_bounds_and_ephemeral_runner_bwrap_isolation",
    "zero_secrets_in_verification_job_and_zero_untrusted_pr_checkout",
    "least_privilege_separation_of_verify_and_publish_authority",
    "immutable_pr_head_sha_and_candidate_digest_binding",
    "authenticated_verification_receipts_and_append_only_records",
    "deterministic_scoring_and_duplicate_reward_hacking_protections",
    "emergency_pause_and_recovery_controls",
)
SCIENTIFIC_VERIFICATION_PREREQUISITES: tuple[str, ...] = (
    "maturity_level_4_plus",
    "frozen_baseline_and_reference_verified",
    "independent_cost_checker",
    "negative_and_boundary_tests",
    "lean_axioms_clean",
    "clean_room_apache2_or_cleared_licence_provenance",
    "strict_improvement_against_incumbent",
)
ORGANISATIONAL_MATURITY_PREREQUISITES: tuple[str, ...] = (
    "multiple_independent_human_security_reviewers",
    "distinct_institutional_representation",
    "three_of_five_steward_quorum",
    "dedicated_non_runner_hosts_cgroups_v2",
    "independent_external_mirrors",
    "third_party_c2sp_witnesses",
    "founder_disappearance_succession_infrastructure",
)

AUTOMATED_OPERATIONAL_OPERATIONS: tuple[str, ...] = (
    "routine_website_updates",
    "sbean_submissions",
    "formal_verification",
    "leaderboard_and_points",
    "approved_gpu_benchmarking",
    "optimiser_discovery",
)
PROTECTED_HUMAN_OPERATIONS: tuple[str, ...] = (
    "changes_to_verification_logic",
    "changes_to_sandbox_isolation",
    "changes_to_deployment_permissions",
    "changes_to_governance_or_trust_roots",
    "scoring_rule_changes",
    "new_competitive_race_activation",
    "production_optimiser_promotion_policy",
)
ALLOWED_ACTOR_KINDS: frozenset[str] = frozenset({
    "human_founder",
    "human_maintainer",
    "human_security_reviewer",
    "automation",
    "ai_agent",
    "bot",
})
_NON_HUMAN_ACTORS: frozenset[str] = frozenset({"automation", "ai_agent", "bot"})
_POLICY_STRICTNESS_RANK: dict[str, int] = {
    "bootstrap_founder_only": 1,
    "bootstrap_founder_plus_security": 2,
    "multi_maintainer_quorum": 3,
}


class ApprovalPolicyError(ValueError):
    """Raised when an operation violates security/approval_policy.json."""


def load_approval_policy(path: Path | str | None = None) -> dict[str, Any]:
    """Load and validate ``security/approval_policy.json``."""
    target = Path(path) if path is not None else DEFAULT_APPROVAL_POLICY_PATH
    data = json.loads(target.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ApprovalPolicyError("approval_policy must be a JSON object.")
    validate_approval_policy(data)
    return data


def validate_approval_policy(policy: Mapping[str, Any]) -> list[str]:
    """Validate an approval policy mapping against ``approval-policy.schema.json``."""
    schema = json.loads(DEFAULT_APPROVAL_POLICY_SCHEMA_PATH.read_text(encoding="utf-8"))
    try:
        validate_against_schema(dict(policy), schema)
        return []
    except ValidationError as exc:
        raise ApprovalPolicyError(f"Invalid approval policy: {exc}") from exc


def assert_operation_allowed(
    operation: str,
    *,
    actor_kind: str,
    policy: Mapping[str, Any] | None = None,
    policy_mode: str | None = None,
) -> dict[str, Any]:
    """Fail closed if an actor attempts an unauthorized operation under the policy matrix."""
    if actor_kind not in ALLOWED_ACTOR_KINDS:
        raise ApprovalPolicyError(f"Unknown actor_kind {actor_kind!r}; expected one of {sorted(ALLOWED_ACTOR_KINDS)}.")

    pol = load_approval_policy() if policy is None else policy
    validate_approval_policy(pol)
    ops = pol["operations"]
    if operation not in ops:
        raise ApprovalPolicyError(f"Unknown operation {operation!r} not declared in approval_policy.json.")

    spec = ops[operation]
    human_req = spec["human_approval"]

    if operation in PROTECTED_HUMAN_OPERATIONS or human_req == "required":
        if actor_kind in _NON_HUMAN_ACTORS:
            raise ApprovalPolicyError(
                f"protected_operation_forbidden_for_automation:{operation}:actor={actor_kind}"
            )
        return {
            "allowed": True,
            "operation": operation,
            "actor_kind": actor_kind,
            "human_approval": "required",
            "requires_multi_maintainer_target": True,
        }

    if operation == "static_website_launch":
        if actor_kind in _NON_HUMAN_ACTORS:
            raise ApprovalPolicyError(
                f"static_website_launch_forbidden_for_automation:actor={actor_kind}"
            )
        eff_mode = policy_mode or spec["policy_mode"]
        if eff_mode == "bootstrap_founder_only" and actor_kind != "human_founder":
            raise ApprovalPolicyError(
                f"static_website_launch_requires_founder_under_bootstrap:actor={actor_kind}"
            )
        return {
            "allowed": True,
            "operation": operation,
            "actor_kind": actor_kind,
            "policy_mode": eff_mode,
            "graduates_to": spec["graduates_to"],
        }

    # Routine operational lane (6 ops): data-only, currently disabled pending prerequisites.
    return {
        "allowed": True,
        "operation": operation,
        "actor_kind": actor_kind,
        "human_approval": "automated",
        "production_status": spec["production_status"],
        "cannot_modify_trusted_software": True,
    }


def assert_policy_consistent_with_release(
    policy: Mapping[str, Any],
    registry: Mapping[str, Any] | None,
    decision: Mapping[str, Any] | None,
    stage: str,
    *,
    strict_exact_mode: bool = False,
) -> list[str]:
    """Return blockers if ``approval_policy``, ``reviewers.json``, ``decision``, and ``stage`` disagree."""
    blockers: list[str] = []
    try:
        validate_approval_policy(policy)
    except ApprovalPolicyError as exc:
        return [f"approval_policy_mismatch:{exc}"]

    launch_spec = policy["operations"]["static_website_launch"]
    pol_mode = str(launch_spec["policy_mode"])
    pol_rank = _POLICY_STRICTNESS_RANK.get(pol_mode, 99)

    dec_mode = decision.get("policy_mode") if isinstance(decision, Mapping) else None
    reg_policy = registry.get("governance_policy") if isinstance(registry, Mapping) else None
    reg_mode = reg_policy.get("stage_0_policy_mode") if isinstance(reg_policy, Mapping) else None

    if isinstance(dec_mode, str) and isinstance(reg_mode, str) and dec_mode != reg_mode:
        blockers.append(f"approval_policy_mismatch:decision={dec_mode!r}!=registry={reg_mode!r}")

    if strict_exact_mode:
        if isinstance(dec_mode, str) and dec_mode != pol_mode:
            blockers.append(f"approval_policy_mismatch:decision={dec_mode!r}!=policy={pol_mode!r}")
        if isinstance(reg_mode, str) and reg_mode != pol_mode:
            blockers.append(f"approval_policy_mismatch:registry={reg_mode!r}!=policy={pol_mode!r}")
    else:
        # Allow stricter-than-baseline modes (e.g. 2-org bootstrap_founder_plus_security)
        # while strictly blocking weaker modes (e.g. bootstrap_founder_only when policy graduated).
        if isinstance(dec_mode, str):
            dec_rank = _POLICY_STRICTNESS_RANK.get(dec_mode, 0)
            if dec_rank < pol_rank:
                blockers.append(
                    f"approval_policy_mismatch:decision={dec_mode!r}_weaker_than_policy={pol_mode!r}"
                )
        if isinstance(reg_mode, str):
            reg_rank = _POLICY_STRICTNESS_RANK.get(reg_mode, 0)
            if reg_rank < pol_rank:
                blockers.append(
                    f"approval_policy_mismatch:registry={reg_mode!r}_weaker_than_policy={pol_mode!r}"
                )

    is_s2_bootstrap_open = (
        stage == "stage_2_competitive_race"
        and policy.get("governance_mode") == "bootstrap_founder_governed"
        and isinstance(decision, Mapping)
        and decision.get("governance_mode") == "bootstrap_founder_governed"
        and decision.get("authorization_mode") == "sole_founder_dispatch_and_commit"
        and decision.get("intake_status") == "open"
    )
    if stage != "stage_0_static_website" and not is_s2_bootstrap_open and (
        dec_mode == "bootstrap_founder_only" or reg_mode == "bootstrap_founder_only"
    ):
        blockers.append(f"approval_policy_mismatch:bootstrap_founder_only_forbidden_for_stage:{stage}")

    return list(dict.fromkeys(blockers))


def assert_governance_mode_consistent(
    policy: Mapping[str, Any],
    registry: Mapping[str, Any] | None = None,
    capabilities_doc: Mapping[str, Any] | None = None,
) -> list[str]:
    """Return blockers if ``governance_mode`` disagrees across policy, registry, and capabilities."""
    errors: list[str] = []
    try:
        validate_approval_policy(policy)
    except ApprovalPolicyError as exc:
        return [f"approval_policy_invalid:{exc}"]

    pol_gm = policy.get("governance_mode")
    if pol_gm not in GOVERNANCE_MODES:
        errors.append(f"invalid_governance_mode:{pol_gm!r}")
        return errors

    if isinstance(registry, Mapping) and "governance_mode" in registry:
        reg_gm = registry.get("governance_mode")
        if reg_gm != pol_gm:
            errors.append(f"governance_mode_mismatch:registry={reg_gm!r}!=policy={pol_gm!r}")

    if isinstance(capabilities_doc, Mapping) and "governance_mode" in capabilities_doc:
        cap_gm = capabilities_doc.get("governance_mode")
        if cap_gm != pol_gm:
            errors.append(f"governance_mode_mismatch:capabilities={cap_gm!r}!=policy={pol_gm!r}")

    grad = policy.get("established_decentralised_graduation_criteria")
    if isinstance(grad, Mapping):
        if grad.get("auto_grant_from_points_or_volume") is not False:
            errors.append("graduation_auto_grant_forbidden")
        if grad.get("steward_quorum_required") != 3 or grad.get("steward_count_target") != 5:
            errors.append("graduation_requires_3_of_5_stewards")

    return list(dict.fromkeys(errors))


def assert_approval_policy_matches_capabilities(
    policy: Mapping[str, Any],
    capabilities_doc: Mapping[str, Any],
) -> list[str]:
    """Return error codes if ``approval_policy.json`` contradicts ``capabilities.json``."""
    errors: list[str] = []
    try:
        validate_approval_policy(policy)
    except ApprovalPolicyError as exc:
        return [f"approval_policy_invalid:{exc}"]

    errors.extend(assert_governance_mode_consistent(policy, capabilities_doc=capabilities_doc))

    caps = capabilities_doc.get("capabilities")
    if not isinstance(caps, Mapping):
        return ["capabilities_missing_map"]
    ops = policy["operations"]

    gpu_cap = caps.get("gpu_benchmarking")
    gpu_op = ops["approved_gpu_benchmarking"]
    if isinstance(gpu_cap, Mapping):
        if gpu_cap.get("status") == "disabled_by_policy" and gpu_op["production_status"] != "disabled_by_policy":
            errors.append("approval_policy_gpu_status_mismatch:expected_disabled_by_policy")
        if gpu_cap.get("enabled_in_production") is True and gpu_op["production_status"] == "disabled_by_policy":
            errors.append("approval_policy_gpu_enabled_contradiction")
    else:
        errors.append("capabilities_missing_gpu_benchmarking")

    promo_cap = caps.get("autonomous_optimiser_promotion")
    promo_op = ops["production_optimiser_promotion_policy"]
    if isinstance(promo_cap, Mapping):
        if promo_cap.get("status") == "disabled_by_policy":
            if promo_op["human_approval"] != "required" or promo_op["cannot_be_automated"] is not True:
                errors.append("approval_policy_autonomous_promo_not_locked")
    else:
        errors.append("capabilities_missing_autonomous_optimiser_promotion")

    if capabilities_doc.get("autonomous_production_promotion_allowed") is not False:
        errors.append("capabilities_autonomous_promotion_must_be_false")

    return list(dict.fromkeys(errors))
