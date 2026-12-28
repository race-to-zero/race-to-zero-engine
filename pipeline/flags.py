# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Disabled-by-default production feature flags & maintainer suspension controls."""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping

from security.roles import ActorIdentity, Role, RoleRegistry
from transparency.cas import CASError, parse_strict_json_bytes

from .boundaries import (
    ALLOWED_DATA_PUBLICATION_PREFIXES,
    BOT_ROLES,
    PROTECTED_SOFTWARE_PREFIXES,
    BotRole,
)

AUTONOMY_CONFIG_SCHEMA_VERSION = "rtz-autonomy-config-v1"
SUBSYSTEMS: tuple[str, ...] = ("intake", "verification", "benchmarking", "publication")

# Production autonomy feature flags — ALL strictly disabled by default.
AUTONOMOUS_PIPELINE_ENABLED: bool = False
AUTONOMOUS_INTAKE_ENABLED: bool = False
AUTONOMOUS_PUBLICATION_ENABLED: bool = False
AUTONOMOUS_GPU_DISPATCH_ENABLED: bool = False

_ALLOWED_CONFIG_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "pipeline_enabled",
    "intake_enabled",
    "publication_enabled",
    "gpu_dispatch_enabled",
    "max_batch_files",
    "max_file_bytes",
    "max_submissions_per_contributor",
    "max_submissions_per_race",
    "max_verify_compute_units",
    "lease_timeout_seconds",
    "min_resume_maintainers",
    "allowed_data_prefixes",
    "protected_software_prefixes",
    "bot_roles",
})


class AutonomyFlagError(ValueError):
    """Raised on invalid autonomy configuration or unauthorized suspension actions."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


@dataclass(frozen=True)
class AutonomyConfig:
    """Immutable configuration for the autonomous data-only pipeline."""

    schema_version: str = AUTONOMY_CONFIG_SCHEMA_VERSION
    pipeline_enabled: bool = AUTONOMOUS_PIPELINE_ENABLED
    intake_enabled: bool = AUTONOMOUS_INTAKE_ENABLED
    publication_enabled: bool = AUTONOMOUS_PUBLICATION_ENABLED
    gpu_dispatch_enabled: bool = AUTONOMOUS_GPU_DISPATCH_ENABLED
    max_batch_files: int = 50
    max_file_bytes: int = 2_000_000
    max_submissions_per_contributor: int = 20
    max_submissions_per_race: int = 200
    max_verify_compute_units: int = 1000
    lease_timeout_seconds: int = 900
    min_resume_maintainers: int = 2
    allowed_data_prefixes: tuple[str, ...] = ALLOWED_DATA_PUBLICATION_PREFIXES
    protected_software_prefixes: tuple[str, ...] = PROTECTED_SOFTWARE_PREFIXES
    bot_roles: dict[str, BotRole] = field(default_factory=lambda: dict(BOT_ROLES))

    def __post_init__(self) -> None:
        if self.schema_version != AUTONOMY_CONFIG_SCHEMA_VERSION:
            raise AutonomyFlagError(f"Unsupported schema_version: {self.schema_version!r}.")
        for attr in ("pipeline_enabled", "intake_enabled", "publication_enabled", "gpu_dispatch_enabled"):
            if not isinstance(getattr(self, attr), bool):
                raise AutonomyFlagError(f"{attr} must be a boolean.")
        if self.min_resume_maintainers < 1:
            raise AutonomyFlagError("min_resume_maintainers must be >= 1.")
        for role_key, role in self.bot_roles.items():
            if not isinstance(role, BotRole):
                raise AutonomyFlagError(f"bot_roles[{role_key!r}] must be a BotRole.")
            if role.admin_bypass is not False:
                raise AutonomyFlagError(f"Bot role {role.name!r} may never have admin_bypass=True.")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "pipeline_enabled": self.pipeline_enabled,
            "intake_enabled": self.intake_enabled,
            "publication_enabled": self.publication_enabled,
            "gpu_dispatch_enabled": self.gpu_dispatch_enabled,
            "max_batch_files": self.max_batch_files,
            "max_file_bytes": self.max_file_bytes,
            "max_submissions_per_contributor": self.max_submissions_per_contributor,
            "max_submissions_per_race": self.max_submissions_per_race,
            "max_verify_compute_units": self.max_verify_compute_units,
            "lease_timeout_seconds": self.lease_timeout_seconds,
            "min_resume_maintainers": self.min_resume_maintainers,
            "allowed_data_prefixes": list(self.allowed_data_prefixes),
            "protected_software_prefixes": list(self.protected_software_prefixes),
            "bot_roles": {
                k: {
                    "name": v.name,
                    "permissions": list(v.permissions),
                    "allowed_prefixes": list(v.allowed_prefixes),
                    "admin_bypass": False,
                }
                for k, v in sorted(self.bot_roles.items())
            },
        }


def default_production_config() -> AutonomyConfig:
    """Return the locked production default config (all autonomy flags False)."""
    return AutonomyConfig(
        pipeline_enabled=False,
        intake_enabled=False,
        publication_enabled=False,
        gpu_dispatch_enabled=False,
    )


def load_autonomy_config(path: str | Path) -> AutonomyConfig:
    """Strictly parse and validate an `rtz-autonomy-config-v1` JSON file."""
    cfg_path = Path(path)
    try:
        raw_bytes = cfg_path.read_bytes()
    except OSError as exc:
        raise AutonomyFlagError(f"Could not read autonomy config {cfg_path}: {exc}") from exc
    if len(raw_bytes) > 65_536:
        raise AutonomyFlagError("Autonomy config exceeds 65,536 byte ceiling.")
    try:
        data = parse_strict_json_bytes(raw_bytes)
    except CASError as exc:
        raise AutonomyFlagError(f"Malformed autonomy config JSON: {exc}") from exc
    if not isinstance(data, Mapping):
        raise AutonomyFlagError("Autonomy config root must be a JSON object.")

    unknown = sorted(set(data.keys()) - _ALLOWED_CONFIG_KEYS)
    if unknown:
        raise AutonomyFlagError(f"Unknown autonomy config key(s): {unknown}.")

    raw_bots = data.get("bot_roles")
    parsed_bots = dict(BOT_ROLES)
    if raw_bots is not None:
        if not isinstance(raw_bots, Mapping):
            raise AutonomyFlagError("bot_roles must be an object.")
        for rk, rv in raw_bots.items():
            if not isinstance(rv, Mapping):
                raise AutonomyFlagError(f"bot_roles[{rk!r}] must be an object.")
            if rv.get("admin_bypass") is not False:
                raise AutonomyFlagError(
                    f"bot_roles[{rk!r}].admin_bypass must be strictly false."
                )
            parsed_bots[str(rk)] = BotRole(
                name=str(rv.get("name", rk)),
                permissions=tuple(str(p) for p in rv.get("permissions", ())),
                allowed_prefixes=tuple(str(p) for p in rv.get("allowed_prefixes", ())),
                admin_bypass=False,
            )

    return AutonomyConfig(
        schema_version=str(data.get("schema_version", AUTONOMY_CONFIG_SCHEMA_VERSION)),
        pipeline_enabled=bool(data["pipeline_enabled"]) if isinstance(data.get("pipeline_enabled"), bool) else False,
        intake_enabled=bool(data["intake_enabled"]) if isinstance(data.get("intake_enabled"), bool) else False,
        publication_enabled=bool(data["publication_enabled"]) if isinstance(data.get("publication_enabled"), bool) else False,
        gpu_dispatch_enabled=bool(data["gpu_dispatch_enabled"]) if isinstance(data.get("gpu_dispatch_enabled"), bool) else False,
        max_batch_files=int(data.get("max_batch_files", 50)),
        max_file_bytes=int(data.get("max_file_bytes", 2_000_000)),
        max_submissions_per_contributor=int(data.get("max_submissions_per_contributor", 20)),
        max_submissions_per_race=int(data.get("max_submissions_per_race", 200)),
        max_verify_compute_units=int(data.get("max_verify_compute_units", 1000)),
        lease_timeout_seconds=int(data.get("lease_timeout_seconds", 900)),
        min_resume_maintainers=int(data.get("min_resume_maintainers", 2)),
        allowed_data_prefixes=tuple(
            str(p) for p in data.get("allowed_data_prefixes", ALLOWED_DATA_PUBLICATION_PREFIXES)
        ),
        protected_software_prefixes=tuple(
            str(p) for p in data.get("protected_software_prefixes", PROTECTED_SOFTWARE_PREFIXES)
        ),
        bot_roles=parsed_bots,
    )


class SuspensionController:
    """Emergency suspension controller usable by ANY T4/T5 security maintainer.

    Explicitly NOT founder-specific: any authorised `Role.T4_REVIEWER` or
    `Role.T5_MAINTAINER` may suspend a race or the entire pipeline immediately.
    Bots and `T0`–`T3` accounts are unconditionally rejected.
    Resuming requires a distinct maintainer from the suspending actor (or
    `min_resume_maintainers` distinct maintainers for quorum).
    """

    def __init__(self, role_registry: RoleRegistry, *, min_resume_maintainers: int = 2) -> None:
        if min_resume_maintainers < 1:
            raise AutonomyFlagError("min_resume_maintainers must be >= 1.")
        self._roles = role_registry
        self._min_resume = min_resume_maintainers
        self._global_suspended: bool = False
        self._global_suspended_by: int | None = None
        self._global_reason: str | None = None
        self._global_resume_approvals: set[int] = set()
        self._suspended_races: dict[str, dict[str, Any]] = {}
        self._suspended_subsystems: dict[str, dict[str, Any]] = {}
        self._audit: list[dict[str, Any]] = []

    def _require_security_maintainer(self, actor: Any) -> ActorIdentity:
        if isinstance(actor, BotRole):
            raise AutonomyFlagError(
                f"Bot role {actor.name!r} may not suspend or resume the pipeline."
            )
        if not isinstance(actor, ActorIdentity):
            raise AutonomyFlagError(
                f"Suspension/resume requires an ActorIdentity (T4/T5), got {type(actor).__name__}."
            )
        if not self._roles.has_role(actor.user_id, Role.T4_REVIEWER):
            raise AutonomyFlagError(
                f"Actor {actor.login}:{actor.user_id} lacks T4_REVIEWER/T5_MAINTAINER authority."
            )
        return actor

    @property
    def audit_log(self) -> tuple[dict[str, Any], ...]:
        return tuple(self._audit)

    def suspend_all(self, actor: Any, *, reason: str) -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        if not isinstance(reason, str) or not reason.strip():
            raise AutonomyFlagError("Suspension reason must be non-empty.")
        self._global_suspended = True
        self._global_suspended_by = ident.effective_operator_id
        self._global_reason = reason.strip()[:512]
        self._global_resume_approvals.clear()
        ev = {
            "action": "suspend_all",
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": self._global_reason,
            "timestamp_utc": _utc_now(),
        }
        self._audit.append(ev)
        return dict(ev)

    def suspend_race(self, actor: Any, race_id: str, *, reason: str) -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        if not isinstance(race_id, str) or not race_id.strip():
            raise AutonomyFlagError("race_id must be non-empty.")
        if not isinstance(reason, str) or not reason.strip():
            raise AutonomyFlagError("Suspension reason must be non-empty.")
        rec = {
            "race_id": race_id.strip(),
            "suspended_by_operator": ident.effective_operator_id,
            "actor_login": ident.login,
            "reason": reason.strip()[:512],
            "timestamp_utc": _utc_now(),
            "resume_approvals": set(),
        }
        self._suspended_races[race_id.strip()] = rec
        ev = {
            "action": "suspend_race",
            "race_id": race_id.strip(),
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": rec["reason"],
            "timestamp_utc": rec["timestamp_utc"],
        }
        self._audit.append(ev)
        return dict(ev)

    def resume_race(self, actor: Any, race_id: str, *, reason: str = "verified_safe") -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        rid = race_id.strip()
        rec = self._suspended_races.get(rid)
        if rec is None:
            return {"action": "resume_race", "race_id": rid, "resumed": True, "already_active": True}
        op_id = ident.effective_operator_id
        # Single-maintainer unilateral resume by the suspending actor is blocked when quorum >= 2
        # or when actor == suspender!
        if op_id == rec["suspended_by_operator"] and self._min_resume >= 2:
            raise AutonomyFlagError(
                "Resuming a suspended race requires a distinct maintainer (or quorum)."
            )
        rec["resume_approvals"].add(op_id)
        approvals_count = len(rec["resume_approvals"])
        distinct_from_suspender = any(a != rec["suspended_by_operator"] for a in rec["resume_approvals"])
        resumed = approvals_count >= self._min_resume or (
            self._min_resume == 1 and distinct_from_suspender
        )
        if resumed:
            del self._suspended_races[rid]
        ev = {
            "action": "resume_race",
            "race_id": rid,
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": str(reason)[:512],
            "approvals": approvals_count,
            "required_approvals": self._min_resume,
            "resumed": resumed,
            "timestamp_utc": _utc_now(),
        }
        self._audit.append(ev)
        return dict(ev)

    def resume_all(self, actor: Any, *, reason: str = "verified_safe") -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        if not self._global_suspended:
            return {"action": "resume_all", "resumed": True, "already_active": True}
        op_id = ident.effective_operator_id
        if op_id == self._global_suspended_by:
            raise AutonomyFlagError(
                "Resuming a globally suspended pipeline requires a distinct maintainer."
            )
        self._global_resume_approvals.add(op_id)
        approvals_count = len(self._global_resume_approvals)
        # Need distinct maintainer(s); when min_resume == 2 require 2 distinct maintainers OR
        # at least min_resume distinct approvals (never counting the suspender alone).
        resumed = approvals_count >= self._min_resume
        if resumed:
            self._global_suspended = False
            self._global_suspended_by = None
            self._global_reason = None
            self._global_resume_approvals.clear()
        ev = {
            "action": "resume_all",
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": str(reason)[:512],
            "approvals": approvals_count,
            "required_approvals": self._min_resume,
            "resumed": resumed,
            "timestamp_utc": _utc_now(),
        }
        self._audit.append(ev)
        return dict(ev)

    def _validate_subsystem(self, subsystem: str) -> str:
        if not isinstance(subsystem, str) or subsystem not in SUBSYSTEMS:
            raise AutonomyFlagError(
                f"Unknown subsystem {subsystem!r}; valid subsystems: {list(SUBSYSTEMS)}."
            )
        return subsystem

    def suspend_subsystem(self, actor: Any, subsystem: str, *, reason: str) -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        sub = self._validate_subsystem(subsystem)
        if not isinstance(reason, str) or not reason.strip():
            raise AutonomyFlagError("Suspension reason must be non-empty.")
        rec = {
            "subsystem": sub,
            "suspended_by_operator": ident.effective_operator_id,
            "actor_login": ident.login,
            "reason": reason.strip()[:512],
            "timestamp_utc": _utc_now(),
            "resume_approvals": set(),
        }
        self._suspended_subsystems[sub] = rec
        ev = {
            "action": "suspend_subsystem",
            "subsystem": sub,
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": rec["reason"],
            "timestamp_utc": rec["timestamp_utc"],
        }
        self._audit.append(ev)
        return dict(ev)

    def resume_subsystem(self, actor: Any, subsystem: str, *, reason: str = "verified_safe") -> dict[str, Any]:
        ident = self._require_security_maintainer(actor)
        sub = self._validate_subsystem(subsystem)
        rec = self._suspended_subsystems.get(sub)
        if rec is None:
            return {"action": "resume_subsystem", "subsystem": sub, "resumed": True, "already_active": True}
        op_id = ident.effective_operator_id
        if op_id == rec["suspended_by_operator"] and self._min_resume >= 2:
            raise AutonomyFlagError(
                f"Resuming subsystem {sub!r} requires a distinct maintainer (or quorum)."
            )
        rec["resume_approvals"].add(op_id)
        approvals_count = len(rec["resume_approvals"])
        distinct_from_suspender = any(a != rec["suspended_by_operator"] for a in rec["resume_approvals"])
        resumed = approvals_count >= self._min_resume or (
            self._min_resume == 1 and distinct_from_suspender
        )
        if resumed:
            del self._suspended_subsystems[sub]
        ev = {
            "action": "resume_subsystem",
            "subsystem": sub,
            "actor_user_id": ident.user_id,
            "actor_login": ident.login,
            "reason": str(reason)[:512],
            "approvals": approvals_count,
            "required_approvals": self._min_resume,
            "resumed": resumed,
            "timestamp_utc": _utc_now(),
        }
        self._audit.append(ev)
        return dict(ev)

    def is_subsystem_suspended(self, subsystem: str) -> bool:
        sub = self._validate_subsystem(subsystem)
        return self._global_suspended or sub in self._suspended_subsystems

    def is_suspended(self, race_id: str | None = None) -> bool:
        if self._global_suspended:
            return True
        if race_id is not None and race_id in self._suspended_races:
            return True
        return False
