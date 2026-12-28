# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Independently assigned T0–T5 role capabilities and separation of duties.

Rules:
- Points, leaderboard rank, submission volume, and reputation NEVER grant
  privileges automatically.
- Self-approval, same-organisation approval, and multi-agent accounts owned by
  the same operator are blocked on all review/approval/revocation actions.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Sequence


class Role(Enum):
    """Independently assigned zero-trust role tiers."""

    T0_VISITOR = "T0_VISITOR"
    T1_CONTRIBUTOR = "T1_CONTRIBUTOR"
    T2_INDEPENDENT_VERIFIER = "T2_INDEPENDENT_VERIFIER"
    T3_APPROVED_GPU_OPERATOR = "T3_APPROVED_GPU_OPERATOR"
    T4_REVIEWER = "T4_REVIEWER"
    T5_MAINTAINER = "T5_MAINTAINER"


ROLE_ORDER: dict[Role, int] = {
    Role.T0_VISITOR: 0,
    Role.T1_CONTRIBUTOR: 1,
    Role.T2_INDEPENDENT_VERIFIER: 2,
    Role.T3_APPROVED_GPU_OPERATOR: 3,
    Role.T4_REVIEWER: 4,
    Role.T5_MAINTAINER: 5,
}

ACTION_REQUIRED_ROLE: dict[str, Role] = {
    "read_public": Role.T0_VISITOR,
    "submit_candidate": Role.T1_CONTRIBUTOR,
    "submit_verification": Role.T2_INDEPENDENT_VERIFIER,
    "submit_gpu_timing": Role.T3_APPROVED_GPU_OPERATOR,
    "approve_review": Role.T4_REVIEWER,
    "approve_race_activation": Role.T5_MAINTAINER,
    "revoke_entry": Role.T4_REVIEWER,
    "manage_roles": Role.T5_MAINTAINER,
    "emergency_stop": Role.T3_APPROVED_GPU_OPERATOR,
}

SEPARATION_OF_DUTIES_ACTIONS: frozenset[str] = frozenset({
    "submit_verification",
    "approve_review",
    "approve_race_activation",
    "revoke_entry",
})

FORBIDDEN_GRANT_INPUTS: frozenset[str] = frozenset({
    "internet_points",
    "leaderboard_rank",
    "submission_count",
    "reputation",
    "points",
    "rank",
})


class RoleError(PermissionError):
    """Raised on unauthorized actions, separation-of-duties violations, or invalid grants."""


@dataclass(frozen=True)
class ActorIdentity:
    """Authenticated actor identity bound to numeric GitHub user/operator IDs."""

    user_id: int
    login: str
    org_id: str | None = None
    operator_user_id: int | None = None

    def __post_init__(self) -> None:
        if isinstance(self.user_id, bool) or not isinstance(self.user_id, int) or self.user_id <= 0:
            raise RoleError(f"user_id must be a positive integer, got {self.user_id!r}.")
        if not isinstance(self.login, str) or not self.login.strip():
            raise RoleError("login must be a non-empty string.")
        if self.operator_user_id is not None:
            if (
                isinstance(self.operator_user_id, bool)
                or not isinstance(self.operator_user_id, int)
                or self.operator_user_id <= 0
            ):
                raise RoleError("operator_user_id must be a positive integer or None.")

    @property
    def effective_operator_id(self) -> int:
        return self.operator_user_id if self.operator_user_id is not None else self.user_id


class RoleRegistry:
    """Explicitly managed T0–T5 role assignment registry with audit history."""

    def __init__(self) -> None:
        self._grants: dict[int, set[Role]] = {}
        self._audit: list[dict[str, Any]] = []

    @property
    def audit_log(self) -> tuple[dict[str, Any], ...]:
        return tuple(self._audit)

    def grant_role(
        self,
        user_id: int,
        role: Role,
        *,
        granted_by: ActorIdentity | None = None,
        reason: str = "",
        **kwargs: Any,
    ) -> None:
        """Independently assign a role. Rejects points/rank/volume inputs unconditionally."""
        if isinstance(user_id, bool) or not isinstance(user_id, int) or user_id <= 0:
            raise RoleError(f"user_id must be a positive integer, got {user_id!r}.")
        if not isinstance(role, Role):
            raise RoleError(f"role must be a Role enum member, got {role!r}.")

        forbidden = sorted(set(kwargs.keys()) & FORBIDDEN_GRANT_INPUTS)
        if forbidden:
            raise RoleError(
                f"Privilege escalation rejected: {forbidden} cannot grant roles or capabilities."
            )
        if kwargs:
            raise RoleError(f"Unexpected role grant parameter(s): {sorted(kwargs.keys())}.")

        if granted_by is not None:
            if granted_by.effective_operator_id == user_id and role in (Role.T4_REVIEWER, Role.T5_MAINTAINER):
                raise RoleError("Self-grant of reviewer/maintainer role rejected.")
            if not self.has_role(granted_by.user_id, Role.T5_MAINTAINER):
                raise RoleError(
                    f"Actor {granted_by.login}:{granted_by.user_id} lacks T5_MAINTAINER to grant roles."
                )

        self._grants.setdefault(user_id, {Role.T0_VISITOR}).add(role)
        self._audit.append({
            "event": "grant",
            "user_id": user_id,
            "role": role.value,
            "granted_by": granted_by.user_id if granted_by is not None else "bootstrap",
            "reason": str(reason)[:256],
        })

    def grant_role_from_request(self, request: Mapping[str, Any], *, granted_by: ActorIdentity | None = None) -> None:
        """Validate a dict-based role grant request, rejecting points/rank/reputation keys."""
        bad = sorted(set(request.keys()) & FORBIDDEN_GRANT_INPUTS)
        if bad:
            raise RoleError(
                f"Privilege escalation rejected: {bad} cannot grant roles or capabilities."
            )
        uid = request.get("user_id")
        role_raw = request.get("role")
        if not isinstance(role_raw, (str, Role)):
            raise RoleError(f"Invalid role value: {role_raw!r}.")
        role = role_raw if isinstance(role_raw, Role) else Role(role_raw)
        self.grant_role(uid, role, granted_by=granted_by, reason=str(request.get("reason", "")))  # type: ignore[arg-type]

    def revoke_role(self, user_id: int, role: Role, *, reason: str = "") -> None:
        roles = self._grants.get(user_id)
        if roles is not None and role in roles and role != Role.T0_VISITOR:
            roles.remove(role)
        self._audit.append({
            "event": "revoke",
            "user_id": user_id,
            "role": role.value,
            "reason": str(reason)[:256],
        })

    def roles_of(self, user_id: int) -> frozenset[Role]:
        return frozenset(self._grants.get(user_id, {Role.T0_VISITOR}))

    def highest_role_of(self, user_id: int) -> Role:
        roles = self.roles_of(user_id)
        return max(roles, key=lambda r: ROLE_ORDER[r])

    def has_role(self, user_id: int, min_role: Role) -> bool:
        return ROLE_ORDER[self.highest_role_of(user_id)] >= ROLE_ORDER[min_role]


def authorize_action(
    registry: RoleRegistry,
    actor: ActorIdentity,
    action: str,
    *,
    target_author_id: int | None = None,
    target_org_id: str | None = None,
) -> dict[str, Any]:
    """Fail-closed authorisation check enforcing T0–T5 roles & separation of duties."""
    required = ACTION_REQUIRED_ROLE.get(action)
    if required is None:
        raise RoleError(f"Unknown action: {action!r}.")

    if not registry.has_role(actor.user_id, required):
        raise RoleError(
            f"Actor {actor.login}:{actor.user_id} ({registry.highest_role_of(actor.user_id).value}) "
            f"lacks required role {required.value} for action {action!r}."
        )

    if action in SEPARATION_OF_DUTIES_ACTIONS:
        if target_author_id is not None:
            if actor.user_id == target_author_id or actor.effective_operator_id == target_author_id:
                raise RoleError(
                    f"Separation-of-duties violation: actor {actor.login}:{actor.user_id} "
                    f"(operator={actor.effective_operator_id}) cannot perform {action!r} on own work."
                )
        if target_org_id and actor.org_id:
            if actor.org_id.strip().lower() == target_org_id.strip().lower():
                raise RoleError(
                    f"Separation-of-duties violation: same-organisation actor ({actor.org_id!r}) "
                    f"cannot perform {action!r}."
                )

    return {
        "allowed": True,
        "action": action,
        "required_role": required.value,
        "actor_user_id": actor.user_id,
        "effective_operator_id": actor.effective_operator_id,
        "actor_role": registry.highest_role_of(actor.user_id).value,
    }


def count_distinct_approvers(
    registry: RoleRegistry,
    approvers: Sequence[ActorIdentity],
    *,
    min_role: Role = Role.T4_REVIEWER,
    target_author_id: int | None = None,
    target_org_id: str | None = None,
) -> dict[str, Any]:
    """Count genuinely independent approvers deduplicated by operator ID AND org ID."""
    seen_operators: set[int] = set()
    seen_orgs: set[str] = set()
    accepted: list[dict[str, Any]] = []
    rejected: list[dict[str, Any]] = []
    target_org_norm = target_org_id.strip().lower() if target_org_id else None

    for actor in approvers:
        op_id = actor.effective_operator_id
        org_norm = actor.org_id.strip().lower() if actor.org_id else None

        if not registry.has_role(actor.user_id, min_role):
            rejected.append({"actor": actor.login, "reason": f"lacks {min_role.value}"})
            continue
        if target_author_id is not None and (actor.user_id == target_author_id or op_id == target_author_id):
            rejected.append({"actor": actor.login, "reason": "self_approval_blocked"})
            continue
        if target_org_norm and org_norm and org_norm == target_org_norm:
            rejected.append({"actor": actor.login, "reason": "same_org_approval_blocked"})
            continue
        if op_id in seen_operators:
            rejected.append({"actor": actor.login, "reason": "duplicate_operator_id"})
            continue
        if org_norm and org_norm in seen_orgs:
            rejected.append({"actor": actor.login, "reason": "duplicate_org_id"})
            continue

        seen_operators.add(op_id)
        if org_norm:
            seen_orgs.add(org_norm)
        accepted.append({
            "user_id": actor.user_id,
            "operator_user_id": op_id,
            "login": actor.login,
            "org_id": actor.org_id,
        })

    return {
        "distinct_count": len(accepted),
        "accepted": accepted,
        "rejected": rejected,
    }
