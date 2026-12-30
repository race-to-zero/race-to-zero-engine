# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable local operator configuration (`rtz-operator-config-v1`).

Security invariants:
- Fail-closed strict validation: rejects unknown keys, duplicate JSON keys,
  non-finite numbers, booleans-as-ints, oversized files, and out-of-range caps.
- Safe defaults: `allow_gpu=False`, `allow_pr_submit=False`,
  `allow_paid_backends=False`, `max_spend_usd=0.0`,
  `allow_cross_device_opt_in=False`, `max_concurrent_tasks=1`.
- Hard ceiling: `max_concurrent_tasks <= 30` per numeric GitHub owner across
  devices, and values `> 1` require explicit `allow_cross_device_opt_in=True`.
- Monotonic narrowing: `narrow_operator_config` and
  `assert_within_operator_config` NEVER silently expand operator permissions or
  resource budgets.
- Copied webpage prompts or untrusted task prose can never modify this config.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import math
from pathlib import Path
import re
from typing import Any, Mapping

from tools.identity import IdentityError, normalize_owner_id, validate_handle
from transparency.cas import CASError, parse_strict_json_bytes
from worker.policy import WorkerPolicy, build_default_policy

OPERATOR_CONFIG_SCHEMA_VERSION = "rtz-operator-config-v1"
DEFAULT_MAX_CONCURRENT_TASKS = 1
HARD_MAX_CONCURRENT_TASKS_PER_OWNER = 30
MAX_WALL_CLOCK_SECONDS = 86_400
MAX_EVALUATION_BUDGET = 10_000_000
MAX_OPERATOR_CONFIG_BYTES = 65_536

VALID_TRACKS: tuple[str, ...] = ("algorithm", "optimiser")
_GPU_DEVICE_RE = re.compile(r"^(?:cuda:)?[0-9]{1,3}$|^[A-Za-z0-9._:-]{1,64}$")

_ALLOWED_TOP_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "operator_github_login",
    "operator_owner_id",
    "cpu_limit",
    "allow_gpu",
    "gpu_devices",
    "memory_limit_mb",
    "wall_clock_budget_seconds",
    "evaluation_budget",
    "allow_pr_submit",
    "allow_cross_device_opt_in",
    "max_concurrent_tasks",
    "allow_paid_backends",
    "max_spend_usd",
    "allowed_tracks",
    "stop_conditions",
    "preferred_races",
    "excluded_races",
})

_ALLOWED_STOP_KEYS: frozenset[str] = frozenset({
    "stop_file",
    "max_consecutive_failures",
    "stop_on_contract_change",
    "stop_on_revocation",
    "stop_on_budget_exhausted",
})

_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|(?:CL|AD|SP)[0-9]{2}|ML[0-9]{3}|OPT-[A-Z0-9][A-Z0-9-]{0,15}|demo-[a-z0-9-]+)$")


class OperatorConfigError(ValueError):
    """Raised on invalid, unsafe, or widening operator configuration requests."""


@dataclass(frozen=True)
class StopConditions:
    """Explicit local stop conditions honored by Race to Zero worker runs."""

    stop_file: Path | None = None
    max_consecutive_failures: int = 10
    stop_on_contract_change: bool = True
    stop_on_revocation: bool = True
    stop_on_budget_exhausted: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "stop_file": str(self.stop_file) if self.stop_file is not None else None,
            "max_consecutive_failures": self.max_consecutive_failures,
            "stop_on_contract_change": self.stop_on_contract_change,
            "stop_on_revocation": self.stop_on_revocation,
            "stop_on_budget_exhausted": self.stop_on_budget_exhausted,
        }


@dataclass(frozen=True)
class OperatorConfig:
    """Immutable local operator permission and resource-budget envelope."""

    schema_version: str = OPERATOR_CONFIG_SCHEMA_VERSION
    operator_github_login: str | None = None
    operator_owner_id: int | None = None
    cpu_limit: int = 1
    allow_gpu: bool = False
    gpu_devices: tuple[str, ...] = ()
    memory_limit_mb: int = 2048
    wall_clock_budget_seconds: int = 1800
    evaluation_budget: int = 1000
    allow_pr_submit: bool = False
    allow_cross_device_opt_in: bool = False
    max_concurrent_tasks: int = DEFAULT_MAX_CONCURRENT_TASKS
    allow_paid_backends: bool = False
    max_spend_usd: float = 0.0
    allowed_tracks: tuple[str, ...] = ("algorithm",)
    stop_conditions: StopConditions = field(default_factory=StopConditions)
    preferred_races: tuple[str, ...] = ()
    excluded_races: tuple[str, ...] = ()

    @property
    def hardware_profile(self) -> str:
        return "gpu" if self.allow_gpu else "cpu-only"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "operator_github_login": self.operator_github_login,
            "operator_owner_id": self.operator_owner_id,
            "cpu_limit": self.cpu_limit,
            "allow_gpu": self.allow_gpu,
            "gpu_devices": list(self.gpu_devices),
            "memory_limit_mb": self.memory_limit_mb,
            "wall_clock_budget_seconds": self.wall_clock_budget_seconds,
            "evaluation_budget": self.evaluation_budget,
            "allow_pr_submit": self.allow_pr_submit,
            "allow_cross_device_opt_in": self.allow_cross_device_opt_in,
            "max_concurrent_tasks": self.max_concurrent_tasks,
            "allow_paid_backends": self.allow_paid_backends,
            "max_spend_usd": self.max_spend_usd,
            "allowed_tracks": list(self.allowed_tracks),
            "stop_conditions": self.stop_conditions.to_dict(),
            "preferred_races": list(self.preferred_races),
            "excluded_races": list(self.excluded_races),
        }

    def to_worker_policy(self, *, allowed_modes: tuple[str, ...] = ("discover", "verify")) -> WorkerPolicy:
        """Convert to a validated local `WorkerPolicy` without widening permissions."""
        return build_default_policy(
            time_budget_seconds=self.wall_clock_budget_seconds,
            cpu_limit=self.cpu_limit,
            memory_limit_mb=self.memory_limit_mb,
            max_spend_usd=self.max_spend_usd,
            allow_paid_backends=self.allow_paid_backends,
            max_active_tasks=self.max_concurrent_tasks,
            allowed_modes=allowed_modes,
            preferred_races=self.preferred_races,
            excluded_races=self.excluded_races,
            hardware_profile=self.hardware_profile,
            stop_file=str(self.stop_conditions.stop_file) if self.stop_conditions.stop_file is not None else None,
        )


def _req_int(val: Any, name: str, *, lo: int, hi: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise OperatorConfigError(f"{name} must be an integer, got {type(val).__name__}.")
    if val < lo or val > hi:
        raise OperatorConfigError(f"{name}={val} out of bounds [{lo}, {hi}].")
    return val


def _req_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise OperatorConfigError(f"{name} must be a boolean, got {type(val).__name__}.")
    return val


def _validate_race_tuple(raw: Any, name: str) -> tuple[str, ...]:
    if not isinstance(raw, (list, tuple)):
        raise OperatorConfigError(f"{name} must be a list of race IDs.")
    if len(raw) > 200:
        raise OperatorConfigError(f"{name} exceeds max length 200.")
    out: list[str] = []
    seen: set[str] = set()
    for item in raw:
        if not isinstance(item, str) or not _RACE_ID_RE.fullmatch(item):
            raise OperatorConfigError(f"Invalid race ID in {name}: {item!r}.")
        if item not in seen:
            seen.add(item)
            out.append(item)
    return tuple(out)


def _validate_stop_conditions(raw: Any) -> StopConditions:
    if raw is None:
        return StopConditions()
    if isinstance(raw, StopConditions):
        raw = raw.to_dict()
    if not isinstance(raw, Mapping):
        raise OperatorConfigError("stop_conditions must be an object.")
    unknown = sorted(set(raw.keys()) - _ALLOWED_STOP_KEYS)
    if unknown:
        raise OperatorConfigError(f"Unknown stop_conditions field(s) rejected: {unknown}.")

    stop_file_raw = raw.get("stop_file")
    if stop_file_raw is None:
        stop_file: Path | None = None
    elif isinstance(stop_file_raw, str) and stop_file_raw.strip():
        if "\x00" in stop_file_raw or len(stop_file_raw) > 512:
            raise OperatorConfigError("Invalid stop_conditions.stop_file path.")
        stop_file = Path(stop_file_raw).expanduser()
    else:
        raise OperatorConfigError("stop_conditions.stop_file must be a non-empty string or null.")

    max_fail = _req_int(
        raw.get("max_consecutive_failures", 10),
        "stop_conditions.max_consecutive_failures",
        lo=1,
        hi=1000,
    )
    return StopConditions(
        stop_file=stop_file,
        max_consecutive_failures=max_fail,
        stop_on_contract_change=_req_bool(raw.get("stop_on_contract_change", True), "stop_conditions.stop_on_contract_change"),
        stop_on_revocation=_req_bool(raw.get("stop_on_revocation", True), "stop_conditions.stop_on_revocation"),
        stop_on_budget_exhausted=_req_bool(raw.get("stop_on_budget_exhausted", True), "stop_conditions.stop_on_budget_exhausted"),
    )


def validate_operator_config(raw_or_cfg: OperatorConfig | Mapping[str, Any]) -> OperatorConfig:
    """Validate an `OperatorConfig` or raw JSON mapping strictly (fail-closed)."""
    if isinstance(raw_or_cfg, OperatorConfig):
        raw: Mapping[str, Any] = raw_or_cfg.to_dict()
    elif isinstance(raw_or_cfg, Mapping):
        raw = raw_or_cfg
    else:
        raise OperatorConfigError(
            f"Operator config must be a mapping or OperatorConfig, got {type(raw_or_cfg).__name__}."
        )

    unknown = sorted(set(raw.keys()) - _ALLOWED_TOP_KEYS)
    if unknown:
        raise OperatorConfigError(f"Unknown operator config field(s) rejected: {unknown}.")

    schema_version = raw.get("schema_version", OPERATOR_CONFIG_SCHEMA_VERSION)
    if schema_version != OPERATOR_CONFIG_SCHEMA_VERSION:
        raise OperatorConfigError(
            f"Unsupported operator config schema_version {schema_version!r}; "
            f"expected {OPERATOR_CONFIG_SCHEMA_VERSION!r}."
        )

    login_raw = raw.get("operator_github_login")
    if login_raw is None:
        operator_login: str | None = None
    else:
        try:
            operator_login = validate_handle(login_raw)
        except IdentityError as exc:
            raise OperatorConfigError(f"Invalid operator_github_login: {exc}") from exc

    owner_id_raw = raw.get("operator_owner_id")
    if owner_id_raw is None:
        operator_owner_id: int | None = None
    else:
        try:
            operator_owner_id = int(normalize_owner_id(owner_id_raw))
        except IdentityError as exc:
            raise OperatorConfigError(f"Invalid operator_owner_id: {exc}") from exc

    cpu_limit = _req_int(raw.get("cpu_limit", 1), "cpu_limit", lo=1, hi=256)
    allow_gpu = _req_bool(raw.get("allow_gpu", False), "allow_gpu")

    gpu_raw = raw.get("gpu_devices", ())
    if not isinstance(gpu_raw, (list, tuple)):
        raise OperatorConfigError("gpu_devices must be a list of device identifiers.")
    if len(gpu_raw) > 16:
        raise OperatorConfigError("gpu_devices exceeds maximum length 16.")
    gpu_devices_list: list[str] = []
    seen_gpu: set[str] = set()
    for dev in gpu_raw:
        if not isinstance(dev, str) or not _GPU_DEVICE_RE.fullmatch(dev):
            raise OperatorConfigError(f"Invalid GPU device identifier: {dev!r}.")
        if dev not in seen_gpu:
            seen_gpu.add(dev)
            gpu_devices_list.append(dev)
    gpu_devices = tuple(gpu_devices_list)
    if gpu_devices and not allow_gpu:
        raise OperatorConfigError(
            "gpu_devices cannot be set when allow_gpu is false."
        )

    memory_limit_mb = _req_int(raw.get("memory_limit_mb", 2048), "memory_limit_mb", lo=64, hi=1_048_576)
    wall_clock = _req_int(
        raw.get("wall_clock_budget_seconds", 1800),
        "wall_clock_budget_seconds",
        lo=1,
        hi=MAX_WALL_CLOCK_SECONDS,
    )
    eval_budget = _req_int(
        raw.get("evaluation_budget", 1000),
        "evaluation_budget",
        lo=1,
        hi=MAX_EVALUATION_BUDGET,
    )

    allow_pr_submit = _req_bool(raw.get("allow_pr_submit", False), "allow_pr_submit")
    if allow_pr_submit and (operator_login is None or operator_owner_id is None):
        raise OperatorConfigError(
            "allow_pr_submit=true requires both operator_github_login and numeric operator_owner_id."
        )

    allow_cross_device = _req_bool(
        raw.get("allow_cross_device_opt_in", False),
        "allow_cross_device_opt_in",
    )
    max_concurrent = _req_int(
        raw.get("max_concurrent_tasks", DEFAULT_MAX_CONCURRENT_TASKS),
        "max_concurrent_tasks",
        lo=1,
        hi=HARD_MAX_CONCURRENT_TASKS_PER_OWNER,
    )
    if max_concurrent > 1 and not allow_cross_device:
        raise OperatorConfigError(
            "max_concurrent_tasks > 1 requires explicit allow_cross_device_opt_in=true "
            f"(hard ceiling {HARD_MAX_CONCURRENT_TASKS_PER_OWNER} per numeric GitHub owner)."
        )

    allow_paid = _req_bool(raw.get("allow_paid_backends", False), "allow_paid_backends")
    spend_raw = raw.get("max_spend_usd", 0.0)
    if isinstance(spend_raw, bool) or not isinstance(spend_raw, (int, float)):
        raise OperatorConfigError("max_spend_usd must be a finite number.")
    max_spend = float(spend_raw)
    if not math.isfinite(max_spend) or max_spend < 0.0 or max_spend > 1000.0:
        raise OperatorConfigError(f"max_spend_usd={max_spend} out of bounds [0, 1000].")
    if max_spend > 0.0 and not allow_paid:
        raise OperatorConfigError(
            "max_spend_usd > 0 rejected: requires explicit allow_paid_backends=true."
        )

    tracks_raw = raw.get("allowed_tracks", ["algorithm"])
    if not isinstance(tracks_raw, (list, tuple)) or not tracks_raw:
        raise OperatorConfigError("allowed_tracks must be a non-empty list.")
    tracks_list: list[str] = []
    for t in tracks_raw:
        if not isinstance(t, str) or t not in VALID_TRACKS:
            raise OperatorConfigError(f"Invalid track {t!r}; allowed: {list(VALID_TRACKS)}.")
        if t not in tracks_list:
            tracks_list.append(t)

    stop_conditions = _validate_stop_conditions(raw.get("stop_conditions"))
    preferred_races = _validate_race_tuple(raw.get("preferred_races", ()), "preferred_races")
    excluded_races = _validate_race_tuple(raw.get("excluded_races", ()), "excluded_races")

    return OperatorConfig(
        schema_version=schema_version,
        operator_github_login=operator_login,
        operator_owner_id=operator_owner_id,
        cpu_limit=cpu_limit,
        allow_gpu=allow_gpu,
        gpu_devices=gpu_devices,
        memory_limit_mb=memory_limit_mb,
        wall_clock_budget_seconds=wall_clock,
        evaluation_budget=eval_budget,
        allow_pr_submit=allow_pr_submit,
        allow_cross_device_opt_in=allow_cross_device,
        max_concurrent_tasks=max_concurrent,
        allow_paid_backends=allow_paid,
        max_spend_usd=max_spend,
        allowed_tracks=tuple(tracks_list),
        stop_conditions=stop_conditions,
        preferred_races=preferred_races,
        excluded_races=excluded_races,
    )


def assert_within_operator_config(base: OperatorConfig, candidate: OperatorConfig) -> None:
    """Enforce monotonic narrowing: `candidate` may NEVER expand `base`'s limits."""
    base = validate_operator_config(base)
    candidate = validate_operator_config(candidate)

    if base.operator_owner_id is not None and candidate.operator_owner_id != base.operator_owner_id:
        raise OperatorConfigError("Cannot change operator_owner_id while narrowing operator config.")
    if candidate.cpu_limit > base.cpu_limit:
        raise OperatorConfigError(f"Cannot expand cpu_limit from {base.cpu_limit} to {candidate.cpu_limit}.")
    if candidate.allow_gpu and not base.allow_gpu:
        raise OperatorConfigError("Cannot enable allow_gpu beyond operator config.")
    if not set(candidate.gpu_devices).issubset(set(base.gpu_devices)):
        raise OperatorConfigError(
            f"Cannot select unapproved GPU devices {sorted(set(candidate.gpu_devices) - set(base.gpu_devices))}."
        )
    if candidate.memory_limit_mb > base.memory_limit_mb:
        raise OperatorConfigError(
            f"Cannot expand memory_limit_mb from {base.memory_limit_mb} to {candidate.memory_limit_mb}."
        )
    if candidate.wall_clock_budget_seconds > base.wall_clock_budget_seconds:
        raise OperatorConfigError(
            f"Cannot expand wall_clock_budget_seconds from {base.wall_clock_budget_seconds} "
            f"to {candidate.wall_clock_budget_seconds}."
        )
    if candidate.evaluation_budget > base.evaluation_budget:
        raise OperatorConfigError(
            f"Cannot expand evaluation_budget from {base.evaluation_budget} to {candidate.evaluation_budget}."
        )
    if candidate.allow_pr_submit and not base.allow_pr_submit:
        raise OperatorConfigError("Cannot enable allow_pr_submit beyond operator config.")
    if candidate.allow_cross_device_opt_in and not base.allow_cross_device_opt_in:
        raise OperatorConfigError("Cannot enable allow_cross_device_opt_in beyond operator config.")
    if candidate.max_concurrent_tasks > base.max_concurrent_tasks:
        raise OperatorConfigError(
            f"Cannot expand max_concurrent_tasks from {base.max_concurrent_tasks} "
            f"to {candidate.max_concurrent_tasks}."
        )
    if candidate.allow_paid_backends and not base.allow_paid_backends:
        raise OperatorConfigError("Cannot enable allow_paid_backends beyond operator config.")
    if candidate.max_spend_usd > base.max_spend_usd:
        raise OperatorConfigError(
            f"Cannot expand max_spend_usd from {base.max_spend_usd} to {candidate.max_spend_usd}."
        )
    if not set(candidate.allowed_tracks).issubset(set(base.allowed_tracks)):
        raise OperatorConfigError(
            f"Cannot widen allowed_tracks beyond {list(base.allowed_tracks)}."
        )
    if candidate.stop_conditions.max_consecutive_failures > base.stop_conditions.max_consecutive_failures:
        raise OperatorConfigError("Cannot weaken stop_conditions.max_consecutive_failures.")
    if base.stop_conditions.stop_on_contract_change and not candidate.stop_conditions.stop_on_contract_change:
        raise OperatorConfigError("Cannot disable stop_conditions.stop_on_contract_change.")
    if base.stop_conditions.stop_on_revocation and not candidate.stop_conditions.stop_on_revocation:
        raise OperatorConfigError("Cannot disable stop_conditions.stop_on_revocation.")
    if base.stop_conditions.stop_on_budget_exhausted and not candidate.stop_conditions.stop_on_budget_exhausted:
        raise OperatorConfigError("Cannot disable stop_conditions.stop_on_budget_exhausted.")


def narrow_operator_config(base: OperatorConfig, overrides: Mapping[str, Any]) -> OperatorConfig:
    """Apply overrides to `base` and fail closed if ANY field expands limits."""
    merged = base.to_dict()
    for k, v in overrides.items():
        if k == "stop_conditions" and isinstance(v, Mapping):
            sc = dict(merged["stop_conditions"])
            sc.update(v)
            merged["stop_conditions"] = sc
        else:
            merged[k] = v
    candidate = validate_operator_config(merged)
    assert_within_operator_config(base, candidate)
    return candidate


def default_operator_config(**overrides: Any) -> OperatorConfig:
    """Construct a safe default `OperatorConfig` (CPU-only, zero spend, no auto-PR)."""
    payload: dict[str, Any] = {"schema_version": OPERATOR_CONFIG_SCHEMA_VERSION}
    payload.update(overrides)
    return validate_operator_config(payload)


def load_operator_config(path: str | Path) -> OperatorConfig:
    """Load and strictly validate an `rtz-operator-config-v1` JSON file."""
    cfg_path = Path(path)
    try:
        raw_bytes = cfg_path.read_bytes()
    except OSError as exc:
        raise OperatorConfigError(f"Could not read operator config at {cfg_path}: {exc}") from exc
    if len(raw_bytes) > MAX_OPERATOR_CONFIG_BYTES:
        raise OperatorConfigError(
            f"Operator config exceeds {MAX_OPERATOR_CONFIG_BYTES} byte ceiling: {cfg_path}"
        )
    try:
        parsed = parse_strict_json_bytes(raw_bytes)
    except CASError as exc:
        raise OperatorConfigError(f"Invalid operator config JSON: {exc}") from exc
    return validate_operator_config(parsed)


def render_default_template() -> str:
    """Return a safe, strict JSON template for contributors to edit locally."""
    return json.dumps(default_operator_config().to_dict(), indent=2) + "\n"
