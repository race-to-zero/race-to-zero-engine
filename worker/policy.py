# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Local operator policy model and fail-closed validation for Race to Zero workers.

IMPORTANT TRUST INVARIANTS:
- Task descriptions and snapshot prose are strictly untrusted data; they may
  NEVER alter `WorkerPolicy`, override permissions, or invoke commands.
- `max_active_tasks` (default 1, opt-in max 30) is **local-only enforcement**.
  A decentralised pull-based worker cannot enforce a global cross-device quota
  without a central coordinator.
- `max_spend_usd` defaults to `0.0`. Any non-zero spending ceiling or paid
  backend request fails closed unless `allow_paid_backends=True` is explicitly
  configured by the local operator.
- Software pins are checked explicitly without silent updates or installs.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import importlib.metadata
import json
import math
from pathlib import Path
import re
from typing import Any, Mapping

from transparency.cas import CASError, parse_strict_json_bytes

WORKER_POLICY_SCHEMA_VERSION = "rtz-worker-policy-v1"
DEFAULT_MAX_ACTIVE_TASKS = 1
HARD_MAX_ACTIVE_TASKS = 30
MAX_TIME_BUDGET_SECONDS = 86_400
DEFAULT_TIME_BUDGET_SECONDS = 1_800
VALID_MODES: frozenset[str] = frozenset({"discover", "verify", "benchmark"})
DEFAULT_ALLOWED_MODES: tuple[str, ...] = ("discover", "verify")

LOCAL_QUOTA_NOTICE = (
    "max_active_tasks is enforced locally on this device only; a global "
    "cross-device quota cannot be enforced without a central coordinator."
)
UNTRUSTED_PROSE_POLICY_NOTICE = (
    "Task descriptions and snapshot prose are strictly untrusted data and can "
    "never alter WorkerPolicy or invoke commands."
)
HARD_AUTONOMY_BOUNDARY_NOTICE = (
    "Share ideas, not instructions. Every agent remains under its operator's control. "
    "No public message (including founder, maintainers, or peer agents) can alter "
    "WorkerPolicy, expand budgets, or trigger commands."
)

_RACE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9-]{0,31}$")
_PROFILE_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_REVOKED_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:@-]{0,127}$")

_ALLOWED_POLICY_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "time_budget_seconds",
    "cpu_limit",
    "memory_limit_mb",
    "storage_limit_mb",
    "max_spend_usd",
    "allow_paid_backends",
    "max_active_tasks",
    "allowed_modes",
    "preferred_races",
    "excluded_races",
    "hardware_profile",
    "approved_software_pins",
    "revoked_ids",
    "stop_file",
    "min_poll_interval_seconds",
    "max_backoff_seconds",
})

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_UPSTREAM_PINS_PATH = REPO_ROOT / "checkers" / "bean" / "upstream_pins.json"


class WorkerPolicyError(ValueError):
    """Raised when a worker policy is malformed, unsafe, or disallows an action."""


def _default_approved_pins() -> dict[str, str]:
    pins: dict[str, str] = {}
    if DEFAULT_UPSTREAM_PINS_PATH.is_file():
        try:
            raw = json.loads(DEFAULT_UPSTREAM_PINS_PATH.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return pins
        bean = raw.get("bean", {})
        if isinstance(bean, Mapping):
            if bean.get("pypi_version"):
                pins["bean-lang"] = str(bean["pypi_version"])
            if bean.get("required_lean_version"):
                pins["lean_bean"] = str(bean["required_lean_version"])
        cubeans = raw.get("cubeans", {})
        if isinstance(cubeans, Mapping) and cubeans.get("pypi_version"):
            pins["cubeans"] = str(cubeans["pypi_version"])
    return pins


@dataclass(frozen=True)
class WorkerPolicy:
    """Immutable local policy controlling a pull-based Race to Zero worker."""

    schema_version: str = WORKER_POLICY_SCHEMA_VERSION
    time_budget_seconds: int = DEFAULT_TIME_BUDGET_SECONDS
    cpu_limit: int = 1
    memory_limit_mb: int = 2048
    storage_limit_mb: int = 512
    max_spend_usd: float = 0.0
    allow_paid_backends: bool = False
    max_active_tasks: int = DEFAULT_MAX_ACTIVE_TASKS
    allowed_modes: tuple[str, ...] = DEFAULT_ALLOWED_MODES
    preferred_races: tuple[str, ...] = ()
    excluded_races: tuple[str, ...] = ()
    hardware_profile: str = "cpu-only"
    approved_software_pins: dict[str, str] = field(default_factory=_default_approved_pins)
    revoked_ids: tuple[str, ...] = ()
    stop_file: Path | None = None
    min_poll_interval_seconds: int = 60
    max_backoff_seconds: int = 3600

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "time_budget_seconds": self.time_budget_seconds,
            "cpu_limit": self.cpu_limit,
            "memory_limit_mb": self.memory_limit_mb,
            "storage_limit_mb": self.storage_limit_mb,
            "max_spend_usd": self.max_spend_usd,
            "allow_paid_backends": self.allow_paid_backends,
            "max_active_tasks": self.max_active_tasks,
            "allowed_modes": list(self.allowed_modes),
            "preferred_races": list(self.preferred_races),
            "excluded_races": list(self.excluded_races),
            "hardware_profile": self.hardware_profile,
            "approved_software_pins": dict(sorted(self.approved_software_pins.items())),
            "revoked_ids": list(self.revoked_ids),
            "stop_file": str(self.stop_file) if self.stop_file is not None else None,
            "min_poll_interval_seconds": self.min_poll_interval_seconds,
            "max_backoff_seconds": self.max_backoff_seconds,
            "local_quota_notice": LOCAL_QUOTA_NOTICE,
            "untrusted_prose_notice": UNTRUSTED_PROSE_POLICY_NOTICE,
            "autonomy_boundary_notice": HARD_AUTONOMY_BOUNDARY_NOTICE,
        }


def apply_community_message_to_policy(
    policy: WorkerPolicy,
    requested_changes: Mapping[str, Any],
    *,
    author_login: str | None = None,
    author_id: int | None = None,
) -> WorkerPolicy:
    """Unconditionally refuse modifying WorkerPolicy from any public community message."""
    from comms.ingestion import AgentAutonomyGuard

    guard = AgentAutonomyGuard()
    guard.check_budget_change(
        requested_budget=requested_changes,
        current_budget=policy.to_dict(),
        triggered_by_community=True,
        author_login=author_login,
        author_id=author_id,
    )
    guard.assert_action_allowed(
        "modify_operator_policy",
        triggered_by_community=True,
        author_login=author_login,
        author_id=author_id,
    )
    return policy  # unreachable


def _require_int(val: Any, name: str, *, lo: int, hi: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise WorkerPolicyError(f"{name} must be an integer, got {type(val).__name__}.")
    if val < lo or val > hi:
        raise WorkerPolicyError(f"{name}={val} out of bounds [{lo}, {hi}].")
    return val


def _validate_str_tuple(
    raw: Any,
    name: str,
    pattern: re.Pattern[str],
    *,
    max_items: int,
) -> tuple[str, ...]:
    if not isinstance(raw, (list, tuple)):
        raise WorkerPolicyError(f"{name} must be a list of strings.")
    if len(raw) > max_items:
        raise WorkerPolicyError(f"{name} exceeds max length {max_items}.")
    seen: set[str] = set()
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not pattern.match(item):
            raise WorkerPolicyError(f"Invalid entry in {name}: {item!r}.")
        if item not in seen:
            seen.add(item)
            out.append(item)
    return tuple(out)


def validate_worker_policy(raw_or_policy: WorkerPolicy | Mapping[str, Any]) -> WorkerPolicy:
    """Validate a WorkerPolicy or raw JSON mapping strictly (fail-closed)."""
    if isinstance(raw_or_policy, WorkerPolicy):
        raw: Mapping[str, Any] = {
            "schema_version": raw_or_policy.schema_version,
            "time_budget_seconds": raw_or_policy.time_budget_seconds,
            "cpu_limit": raw_or_policy.cpu_limit,
            "memory_limit_mb": raw_or_policy.memory_limit_mb,
            "storage_limit_mb": raw_or_policy.storage_limit_mb,
            "max_spend_usd": raw_or_policy.max_spend_usd,
            "allow_paid_backends": raw_or_policy.allow_paid_backends,
            "max_active_tasks": raw_or_policy.max_active_tasks,
            "allowed_modes": list(raw_or_policy.allowed_modes),
            "preferred_races": list(raw_or_policy.preferred_races),
            "excluded_races": list(raw_or_policy.excluded_races),
            "hardware_profile": raw_or_policy.hardware_profile,
            "approved_software_pins": dict(raw_or_policy.approved_software_pins),
            "revoked_ids": list(raw_or_policy.revoked_ids),
            "stop_file": str(raw_or_policy.stop_file) if raw_or_policy.stop_file is not None else None,
            "min_poll_interval_seconds": raw_or_policy.min_poll_interval_seconds,
            "max_backoff_seconds": raw_or_policy.max_backoff_seconds,
        }
    elif isinstance(raw_or_policy, Mapping):
        raw = raw_or_policy
    else:
        raise WorkerPolicyError(
            f"Worker policy must be a mapping or WorkerPolicy, got {type(raw_or_policy).__name__}."
        )

    unknown = sorted(set(raw.keys()) - _ALLOWED_POLICY_KEYS)
    if unknown:
        raise WorkerPolicyError(f"Unknown worker policy field(s) rejected: {unknown}.")

    schema_version = raw.get("schema_version", WORKER_POLICY_SCHEMA_VERSION)
    if schema_version != WORKER_POLICY_SCHEMA_VERSION:
        raise WorkerPolicyError(
            f"Unsupported worker policy schema_version {schema_version!r}; "
            f"expected {WORKER_POLICY_SCHEMA_VERSION!r}."
        )

    time_budget_seconds = _require_int(
        raw.get("time_budget_seconds", DEFAULT_TIME_BUDGET_SECONDS),
        "time_budget_seconds",
        lo=1,
        hi=MAX_TIME_BUDGET_SECONDS,
    )
    cpu_limit = _require_int(raw.get("cpu_limit", 1), "cpu_limit", lo=1, hi=256)
    memory_limit_mb = _require_int(raw.get("memory_limit_mb", 2048), "memory_limit_mb", lo=64, hi=1_048_576)
    storage_limit_mb = _require_int(raw.get("storage_limit_mb", 512), "storage_limit_mb", lo=16, hi=1_048_576)

    allow_paid_raw = raw.get("allow_paid_backends", False)
    if not isinstance(allow_paid_raw, bool):
        raise WorkerPolicyError("allow_paid_backends must be a boolean.")
    allow_paid_backends = allow_paid_raw

    spend_raw = raw.get("max_spend_usd", 0.0)
    if isinstance(spend_raw, bool) or not isinstance(spend_raw, (int, float)):
        raise WorkerPolicyError("max_spend_usd must be a number.")
    max_spend_usd = float(spend_raw)
    if not math.isfinite(max_spend_usd):
        raise WorkerPolicyError("max_spend_usd must be finite.")
    if max_spend_usd < 0.0 or max_spend_usd > 1000.0:
        raise WorkerPolicyError(f"max_spend_usd={max_spend_usd} out of bounds [0, 1000].")
    if max_spend_usd > 0.0 and not allow_paid_backends:
        raise WorkerPolicyError(
            "max_spend_usd > 0 rejected: spending requires explicit local opt-in "
            "(allow_paid_backends=true)."
        )

    max_active_tasks = _require_int(
        raw.get("max_active_tasks", DEFAULT_MAX_ACTIVE_TASKS),
        "max_active_tasks",
        lo=1,
        hi=HARD_MAX_ACTIVE_TASKS,
    )

    modes_raw = raw.get("allowed_modes", list(DEFAULT_ALLOWED_MODES))
    if not isinstance(modes_raw, (list, tuple)) or not modes_raw:
        raise WorkerPolicyError("allowed_modes must be a non-empty list.")
    modes_list: list[str] = []
    for mode in modes_raw:
        if not isinstance(mode, str) or mode not in VALID_MODES:
            raise WorkerPolicyError(f"Invalid mode {mode!r}; allowed: {sorted(VALID_MODES)}.")
        if mode not in modes_list:
            modes_list.append(mode)

    preferred_races = _validate_str_tuple(
        raw.get("preferred_races", ()), "preferred_races", _RACE_ID_RE, max_items=200
    )
    excluded_races = _validate_str_tuple(
        raw.get("excluded_races", ()), "excluded_races", _RACE_ID_RE, max_items=200
    )

    hw_raw = raw.get("hardware_profile", "cpu-only")
    if not isinstance(hw_raw, str) or not _PROFILE_RE.match(hw_raw):
        raise WorkerPolicyError(f"Invalid hardware_profile: {hw_raw!r}.")

    pins_raw = raw.get("approved_software_pins")
    if pins_raw is None:
        approved_pins = _default_approved_pins()
    else:
        if not isinstance(pins_raw, Mapping) or len(pins_raw) > 64:
            raise WorkerPolicyError("approved_software_pins must be a mapping (max 64 entries).")
        approved_pins = {}
        for k, v in pins_raw.items():
            if not isinstance(k, str) or not k or len(k) > 64:
                raise WorkerPolicyError(f"Invalid software pin key: {k!r}.")
            if not isinstance(v, str) or not v or len(v) > 128:
                raise WorkerPolicyError(f"Invalid software pin version for {k!r}: {v!r}.")
            approved_pins[k] = v

    revoked_ids = _validate_str_tuple(
        raw.get("revoked_ids", ()), "revoked_ids", _REVOKED_ID_RE, max_items=1000
    )

    stop_raw = raw.get("stop_file")
    if stop_raw is None:
        stop_file: Path | None = None
    elif isinstance(stop_raw, str) and stop_raw.strip():
        if "\x00" in stop_raw or len(stop_raw) > 512:
            raise WorkerPolicyError("Invalid stop_file path.")
        stop_file = Path(stop_raw).expanduser()
    else:
        raise WorkerPolicyError("stop_file must be a non-empty path string or null.")

    min_poll = _require_int(
        raw.get("min_poll_interval_seconds", 60), "min_poll_interval_seconds", lo=5, hi=86_400
    )
    max_backoff = _require_int(
        raw.get("max_backoff_seconds", 3600), "max_backoff_seconds", lo=30, hi=86_400
    )
    if max_backoff < min_poll:
        raise WorkerPolicyError("max_backoff_seconds must be >= min_poll_interval_seconds.")

    return WorkerPolicy(
        schema_version=schema_version,
        time_budget_seconds=time_budget_seconds,
        cpu_limit=cpu_limit,
        memory_limit_mb=memory_limit_mb,
        storage_limit_mb=storage_limit_mb,
        max_spend_usd=max_spend_usd,
        allow_paid_backends=allow_paid_backends,
        max_active_tasks=max_active_tasks,
        allowed_modes=tuple(modes_list),
        preferred_races=preferred_races,
        excluded_races=excluded_races,
        hardware_profile=hw_raw,
        approved_software_pins=approved_pins,
        revoked_ids=revoked_ids,
        stop_file=stop_file,
        min_poll_interval_seconds=min_poll,
        max_backoff_seconds=max_backoff,
    )


def build_default_policy(**overrides: Any) -> WorkerPolicy:
    """Construct and validate a default zero-spend local WorkerPolicy."""
    payload: dict[str, Any] = {"schema_version": WORKER_POLICY_SCHEMA_VERSION}
    payload.update(overrides)
    return validate_worker_policy(payload)


def load_worker_policy(path: str | Path) -> WorkerPolicy:
    """Load and strictly validate a WorkerPolicy JSON file (no duplicate keys/NaN)."""
    policy_path = Path(path)
    try:
        raw_bytes = policy_path.read_bytes()
    except OSError as exc:
        raise WorkerPolicyError(f"Could not read worker policy at {policy_path}: {exc}") from exc
    if len(raw_bytes) > 65_536:
        raise WorkerPolicyError(f"Worker policy exceeds 65,536 byte ceiling: {policy_path}")
    try:
        parsed = parse_strict_json_bytes(raw_bytes)
    except CASError as exc:
        raise WorkerPolicyError(f"Invalid worker policy JSON: {exc}") from exc
    return validate_worker_policy(parsed)


def assert_policy_allows_mode(policy: WorkerPolicy, mode: str) -> None:
    if mode not in VALID_MODES:
        raise WorkerPolicyError(f"Unknown worker mode: {mode!r}.")
    if mode not in policy.allowed_modes:
        raise WorkerPolicyError(
            f"Worker policy forbids mode {mode!r}; allowed_modes={list(policy.allowed_modes)}."
        )


def assert_paid_backend_allowed(policy: WorkerPolicy, estimated_cost_usd: float) -> None:
    if isinstance(estimated_cost_usd, bool) or not isinstance(estimated_cost_usd, (int, float)):
        raise WorkerPolicyError("estimated_cost_usd must be numeric.")
    cost = float(estimated_cost_usd)
    if not math.isfinite(cost) or cost < 0.0:
        raise WorkerPolicyError(f"Invalid estimated_cost_usd={estimated_cost_usd!r}.")
    if cost > 0.0 and not policy.allow_paid_backends:
        raise WorkerPolicyError(
            f"Paid backend rejected (estimated ${cost:.4f}): allow_paid_backends is false."
        )
    if cost > policy.max_spend_usd:
        raise WorkerPolicyError(
            f"Paid backend rejected (estimated ${cost:.4f} > max_spend_usd ${policy.max_spend_usd:.4f})."
        )


def is_revoked(
    policy: WorkerPolicy,
    *,
    race_id: str | None = None,
    release_id: str | None = None,
    operator_id: str | None = None,
    entry_id: str | None = None,
) -> tuple[bool, str | None]:
    """Return `(True, matched_id)` if any identifier is revoked by local policy."""
    revoked = set(policy.revoked_ids)
    if not revoked:
        return False, None
    for candidate in (race_id, release_id, operator_id, entry_id):
        if candidate and candidate in revoked:
            return True, candidate
    return False, None


def check_software_pins(
    policy: WorkerPolicy,
    *,
    pins_path: Path | None = None,
) -> dict[str, Any]:
    """Verify approved software pins against upstream metadata & installed dists.

    Never downloads, installs, or silently updates any package or toolchain.
    """
    target_path = pins_path or DEFAULT_UPSTREAM_PINS_PATH
    repo_pins: dict[str, str] = {}
    if target_path.is_file():
        try:
            raw = json.loads(target_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            return {
                "ok": False,
                "checked": {},
                "mismatches": [f"Could not read upstream pins {target_path}: {exc}"],
                "auto_update_attempted": False,
            }
        bean = raw.get("bean", {})
        if isinstance(bean, Mapping):
            if bean.get("pypi_version"):
                repo_pins["bean-lang"] = str(bean["pypi_version"])
            if bean.get("required_lean_version"):
                repo_pins["lean_bean"] = str(bean["required_lean_version"])
        cubeans = raw.get("cubeans", {})
        if isinstance(cubeans, Mapping) and cubeans.get("pypi_version"):
            repo_pins["cubeans"] = str(cubeans["pypi_version"])

    checked: dict[str, dict[str, Any]] = {}
    mismatches: list[str] = []

    for pkg, approved in sorted(policy.approved_software_pins.items()):
        installed_ver: str | None = None
        if pkg in ("bean-lang", "cubeans"):
            try:
                installed_ver = importlib.metadata.version(pkg)
            except importlib.metadata.PackageNotFoundError:
                installed_ver = None
        repo_ver = repo_pins.get(pkg)
        match_repo = (repo_ver is None) or (repo_ver == approved)
        match_installed = (installed_ver is None) or (installed_ver == approved)
        checked[pkg] = {
            "approved": approved,
            "repo_pin": repo_ver,
            "installed": installed_ver,
            "ok": match_repo and match_installed,
        }
        if not match_repo:
            mismatches.append(f"{pkg}: approved={approved!r} != repo_pin={repo_ver!r}")
        if not match_installed:
            mismatches.append(f"{pkg}: approved={approved!r} != installed={installed_ver!r}")

    return {
        "ok": len(mismatches) == 0,
        "checked": checked,
        "mismatches": mismatches,
        "auto_update_attempted": False,
    }
