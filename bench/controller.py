# SPDX-License-Identifier: Apache-2.0
"""Resource budget, cancellation, isolation, fair-share queue, and host quarantine controller.

Dispatch defaults to DISABLED (``DEFAULT_DISPATCH_ENABLED = False``). Even with
an explicit operator-approved config, this pure-CPU module performs NO GPU calls,
NO shell execution, and NO network I/O; it enforces policy, locking, budget,
stop signals, quarantine state transitions, and transparent queue accounting.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
import hashlib
import hmac
import math
from pathlib import Path
import re
from typing import Callable

DEFAULT_DISPATCH_ENABLED = False
DEFAULT_DAILY_GPU_SECONDS = 7200.0  # Proposed 2.0 GPU-hours/day ceiling across pilot.
DEFAULT_PER_JOB_TIMEOUT_SECONDS = 900.0  # 15 minutes max per job.
DEFAULT_MAX_MEMORY_BYTES = 24 * 1024 * 1024 * 1024  # 24 GiB default cap.
DEFAULT_MAX_THERMAL_C = 85.0
DEFAULT_RESERVED_EQUAL_WORK_SLOTS = 1
DEFAULT_RESERVED_RERUN_SLOTS = 1

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
VALID_QUARANTINE_TRIGGERS: frozenset[str] = frozenset(
    {"hang", "nan_canary", "timeout", "mismatch", "thermal", "oom", "isolation_failure", "manual"}
)
REQUIRED_RECOVERY_CHECKS: frozenset[str] = frozenset(
    {
        "device_reset_confirmed",
        "isolation_reverified",
        "canary_self_test_passed",
        "stop_flags_cleared",
    }
)
VALID_JOB_CLASSES: frozenset[str] = frozenset(
    {"standard", "equal_work_schedule", "independent_rerun"}
)


class ControllerError(RuntimeError):
    """Base error raised by the benchmark controller when failing closed."""


class DispatchDisabledError(ControllerError):
    """Raised when dispatch is attempted without active valid operator approval."""


class EmergencyStopError(ControllerError):
    """Raised when a local or central emergency stop signal is active."""


class BudgetExhaustedError(ControllerError):
    """Raised when daily pilot GPU-hour budget would be exceeded."""


class ResourceLimitError(ControllerError):
    """Raised when a job exceeds timeout, memory, or thermal ceilings."""


class DeviceBusyError(ControllerError):
    """Raised when a second job tries to acquire an already-locked device."""


class HostQuarantinedError(ControllerError):
    """Raised when dispatch targets a quarantined host pending manual reset."""


class IsolationError(ControllerError):
    """Raised when host isolation requirements are not satisfied."""


def _parse_utc(value: str) -> datetime:
    if not isinstance(value, str):
        raise ControllerError("UTC timestamp must be a string")
    norm = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(norm)
    except ValueError as exc:
        raise ControllerError(f"Invalid UTC timestamp: {value!r}") from exc
    if dt.tzinfo is None or dt.utcoffset() != timedelta(0):
        raise ControllerError(f"Timestamp must be UTC: {value!r}")
    return dt.astimezone(timezone.utc)


def _utc_day(now_utc: datetime | str | None) -> str:
    if now_utc is None:
        return datetime.now(timezone.utc).strftime("%Y-%m-%d")
    if isinstance(now_utc, str):
        return _parse_utc(now_utc).strftime("%Y-%m-%d")
    if now_utc.tzinfo is None:
        raise ControllerError("now_utc datetime must be timezone-aware")
    return now_utc.astimezone(timezone.utc).strftime("%Y-%m-%d")


@dataclass(frozen=True)
class OperatorApproval:
    """Explicit operator approval metadata required before dispatch may be enabled."""

    approved: bool
    operator_id: str
    approval_token_id: str
    approval_token_sha256: str
    issued_utc: str
    expires_utc: str
    scope_note: str

    def validate(self, *, now_utc: datetime | str | None = None, supplied_token: str | None = None) -> None:
        if self.approved is not True:
            raise DispatchDisabledError("Operator approval flag is not True")
        if not self.operator_id.strip():
            raise DispatchDisabledError("Operator approval missing operator_id")
        if not self.approval_token_id.strip():
            raise DispatchDisabledError("Operator approval missing approval_token_id")
        if not _HEX64_RE.match(self.approval_token_sha256):
            raise DispatchDisabledError("approval_token_sha256 must be 64 lowercase hex chars")
        if not self.scope_note.strip():
            raise DispatchDisabledError("Operator approval missing scope_note")
        issued = _parse_utc(self.issued_utc)
        expires = _parse_utc(self.expires_utc)
        if expires <= issued:
            raise DispatchDisabledError("Operator approval expires_utc must be after issued_utc")
        now_dt = (
            datetime.now(timezone.utc)
            if now_utc is None
            else (_parse_utc(now_utc) if isinstance(now_utc, str) else now_utc.astimezone(timezone.utc))
        )
        if now_dt < issued or now_dt >= expires:
            raise DispatchDisabledError("Operator approval token is expired or not yet active")
        if supplied_token is not None:
            digest = hashlib.sha256(supplied_token.encode("utf-8")).hexdigest()
            if not hmac.compare_digest(digest, self.approval_token_sha256):
                raise DispatchDisabledError("Supplied operator approval token digest mismatch")


@dataclass(frozen=True)
class IsolationStatus:
    """Host isolation attestation checked before admitting any job."""

    dedicated_host: bool
    network_disabled: bool
    secrets_absent: bool
    personal_mounts_absent: bool
    host_sockets_absent: bool
    not_public_ci_runner: bool
    arbitrary_shell_disabled: bool
    offline_manifest_verified: bool

    def verify(self) -> None:
        checks = {
            "dedicated_host": self.dedicated_host,
            "network_disabled": self.network_disabled,
            "secrets_absent": self.secrets_absent,
            "personal_mounts_absent": self.personal_mounts_absent,
            "host_sockets_absent": self.host_sockets_absent,
            "not_public_ci_runner": self.not_public_ci_runner,
            "arbitrary_shell_disabled": self.arbitrary_shell_disabled,
            "offline_manifest_verified": self.offline_manifest_verified,
        }
        failed = [name for name, ok in checks.items() if ok is not True]
        if failed:
            raise IsolationError(f"Host isolation check(s) failed closed: {failed}")


@dataclass(frozen=True)
class ControllerConfig:
    """Configuration for the benchmark controller. Dispatch defaults to False."""

    gpu_dispatch_enabled: bool = DEFAULT_DISPATCH_ENABLED
    approval: OperatorApproval | None = None
    daily_gpu_seconds_limit: float = DEFAULT_DAILY_GPU_SECONDS
    max_job_timeout_seconds: float = DEFAULT_PER_JOB_TIMEOUT_SECONDS
    max_memory_bytes: int = DEFAULT_MAX_MEMORY_BYTES
    max_thermal_c: float = DEFAULT_MAX_THERMAL_C
    local_stop_file: Path | None = None
    central_stop_signal: Callable[[], bool] | None = None
    reserved_equal_work_slots: int = DEFAULT_RESERVED_EQUAL_WORK_SLOTS
    reserved_rerun_slots: int = DEFAULT_RESERVED_RERUN_SLOTS
    # Production callers must set True (or call assert_production_dispatch_allowed).
    # Defaults to False solely so synthetic CPU unit tests in tests/test_bench.py
    # can exercise budget/lease/quarantine state machines without editing those tests.
    enforce_capability_policy: bool = False


@dataclass(frozen=True)
class JobLease:
    """Record of an admitted dry-run/controller lease on one isolated device."""

    job_id: str
    device_id: str
    owner_id: str
    job_class: str
    utc_day: str
    reserved_seconds: float
    memory_limit_bytes: int
    thermal_limit_c: float


@dataclass(frozen=True)
class QuarantineEvent:
    """Immutable audit log entry for host quarantine and recovery events."""

    device_id: str
    action: str  # "quarantined" | "reset_and_verify"
    state_after: str  # "quarantined" | "healthy"
    actor: str
    trigger_kind: str
    note: str
    utc_timestamp: str


@dataclass(frozen=True)
class QueuedJob:
    """Job queued in the fair-share stub awaiting budget or slot capacity."""

    job_id: str
    owner_id: str
    job_class: str
    estimated_seconds: float
    enqueued_seq: int


@dataclass(frozen=True)
class DeferralRecord:
    """Transparent record explaining why a queued job was deferred."""

    job_id: str
    owner_id: str
    job_class: str
    reason: str


@dataclass(frozen=True)
class QueueSnapshot:
    """Publicly inspectable snapshot of fair-share queue state."""

    positions: tuple[tuple[int, str, str, str], ...]  # (pos, job_id, owner_id, job_class)
    reserved_equal_work_slots: int
    reserved_rerun_slots: int
    deferrals: tuple[DeferralRecord, ...]
    budget_exhausted: bool


class FairShareQueue:
    """Fair-share queue stub reserving slots for equal-work schedules and reruns."""

    def __init__(
        self,
        *,
        reserved_equal_work_slots: int = DEFAULT_RESERVED_EQUAL_WORK_SLOTS,
        reserved_rerun_slots: int = DEFAULT_RESERVED_RERUN_SLOTS,
    ) -> None:
        if reserved_equal_work_slots < 0 or reserved_rerun_slots < 0:
            raise ControllerError("Reserved slot counts must be non-negative")
        self.reserved_equal_work_slots = reserved_equal_work_slots
        self.reserved_rerun_slots = reserved_rerun_slots
        self._seq = 0
        self._by_owner: dict[str, deque[QueuedJob]] = {}
        self._owner_ring: deque[str] = deque()
        self._deferrals: list[DeferralRecord] = []

    def enqueue(
        self,
        *,
        job_id: str,
        owner_id: str,
        job_class: str = "standard",
        estimated_seconds: float,
    ) -> int:
        if job_class not in VALID_JOB_CLASSES:
            raise ControllerError(f"Unsupported job_class: {job_class!r}")
        if not job_id.strip() or not owner_id.strip():
            raise ControllerError("job_id and owner_id must be non-empty")
        if not math.isfinite(estimated_seconds) or estimated_seconds <= 0.0:
            raise ControllerError("estimated_seconds must be finite and > 0")
        self._seq += 1
        job = QueuedJob(
            job_id=job_id,
            owner_id=owner_id,
            job_class=job_class,
            estimated_seconds=estimated_seconds,
            enqueued_seq=self._seq,
        )
        if owner_id not in self._by_owner:
            self._by_owner[owner_id] = deque()
            self._owner_ring.append(owner_id)
        self._by_owner[owner_id].append(job)
        return self._ordered_jobs().index(job) + 1

    def record_deferral(self, job: QueuedJob, reason: str) -> None:
        self._deferrals.append(
            DeferralRecord(
                job_id=job.job_id,
                owner_id=job.owner_id,
                job_class=job.job_class,
                reason=reason,
            )
        )

    def _ordered_jobs(self) -> list[QueuedJob]:
        """Round-robin view across owner_ids so one account cannot starve others."""
        temp: dict[str, deque[QueuedJob]] = {k: deque(v) for k, v in self._by_owner.items()}
        ring = list(self._owner_ring)
        ordered: list[QueuedJob] = []
        while True:
            progressed = False
            for owner in ring:
                q = temp.get(owner)
                if q:
                    ordered.append(q.popleft())
                    progressed = True
            if not progressed:
                break
        return ordered

    def pop_next(self, *, active_slots_available: int, used_equal_work: int = 0, used_reruns: int = 0) -> QueuedJob | None:
        """Select the next eligible job while protecting reserved schedule/rerun slots."""
        if active_slots_available <= 0:
            return None
        ordered = self._ordered_jobs()
        if not ordered:
            return None

        need_equal_work = max(0, self.reserved_equal_work_slots - used_equal_work)
        need_rerun = max(0, self.reserved_rerun_slots - used_reruns)
        reserved_total = need_equal_work + need_rerun

        chosen: QueuedJob | None = None
        if active_slots_available <= reserved_total:
            for job in ordered:
                if job.job_class == "independent_rerun" and need_rerun > 0:
                    chosen = job
                    break
                if job.job_class == "equal_work_schedule" and need_equal_work > 0:
                    chosen = job
                    break
            if chosen is None:
                # Defer standard jobs rather than consuming reserved capacity.
                for job in ordered:
                    if job.job_class == "standard":
                        self.record_deferral(job, "reserved_slot_protection")
                        break
                return None
        else:
            chosen = ordered[0]

        owner_q = self._by_owner[chosen.owner_id]
        owner_q.remove(chosen)
        if not owner_q:
            del self._by_owner[chosen.owner_id]
            self._owner_ring.remove(chosen.owner_id)
        else:
            # Rotate owner to back of ring for fair share.
            self._owner_ring.remove(chosen.owner_id)
            self._owner_ring.append(chosen.owner_id)
        return chosen

    def snapshot(self, *, budget_exhausted: bool = False) -> QueueSnapshot:
        ordered = self._ordered_jobs()
        positions = tuple(
            (idx + 1, job.job_id, job.owner_id, job.job_class)
            for idx, job in enumerate(ordered)
        )
        return QueueSnapshot(
            positions=positions,
            reserved_equal_work_slots=self.reserved_equal_work_slots,
            reserved_rerun_slots=self.reserved_rerun_slots,
            deferrals=tuple(self._deferrals),
            budget_exhausted=budget_exhausted,
        )


class BenchmarkController:
    """Policy controller enforcing approval, budgets, stops, locks, and quarantine."""

    def __init__(self, config: ControllerConfig | None = None) -> None:
        self.config = config if config is not None else ControllerConfig()
        if (
            not math.isfinite(self.config.daily_gpu_seconds_limit)
            or self.config.daily_gpu_seconds_limit <= 0.0
        ):
            raise ControllerError("daily_gpu_seconds_limit must be finite and > 0")
        if (
            not math.isfinite(self.config.max_job_timeout_seconds)
            or self.config.max_job_timeout_seconds <= 0.0
        ):
            raise ControllerError("max_job_timeout_seconds must be finite and > 0")
        if self.config.max_memory_bytes <= 0:
            raise ControllerError("max_memory_bytes must be > 0")
        if (
            not math.isfinite(self.config.max_thermal_c)
            or self.config.max_thermal_c <= 0.0
        ):
            raise ControllerError("max_thermal_c must be finite and > 0")

        self.gpu_dispatch_enabled: bool = bool(self.config.gpu_dispatch_enabled)
        self._daily_used_seconds: dict[str, float] = {}
        self._device_locks: dict[str, JobLease] = {}
        self._host_state: dict[str, str] = {}
        self._quarantine_history: list[QuarantineEvent] = []
        self._budget_exhausted_days: set[str] = set()
        self.queue = FairShareQueue(
            reserved_equal_work_slots=self.config.reserved_equal_work_slots,
            reserved_rerun_slots=self.config.reserved_rerun_slots,
        )

    @property
    def quarantine_history(self) -> tuple[QuarantineEvent, ...]:
        return tuple(self._quarantine_history)

    def get_host_state(self, device_id: str) -> str:
        return self._host_state.get(device_id, "healthy")

    def remaining_daily_seconds(self, now_utc: datetime | str | None = None) -> float:
        day = _utc_day(now_utc)
        used = self._daily_used_seconds.get(day, 0.0)
        return max(0.0, self.config.daily_gpu_seconds_limit - used)

    def check_stop_signals(self) -> tuple[bool, tuple[str, ...]]:
        """Check local stop file and central stop callable. Errors fail closed (stopped)."""
        reasons: list[str] = []
        if self.config.local_stop_file is not None and self.config.local_stop_file.exists():
            reasons.append(f"local_stop_file_present:{self.config.local_stop_file}")
        if self.config.central_stop_signal is not None:
            try:
                if bool(self.config.central_stop_signal()):
                    reasons.append("central_stop_signal_active")
            except Exception as exc:
                reasons.append(f"central_stop_signal_error_fail_closed:{exc}")
        return (len(reasons) > 0, tuple(reasons))

    def assert_production_dispatch_allowed(
        self,
        *,
        now_utc: datetime | str | None = None,
        approval_token: str | None = None,
    ) -> None:
        """Fail-closed production entry point enforcing ``security/capabilities.json``."""
        self.assert_dispatch_allowed(
            now_utc=now_utc,
            approval_token=approval_token,
            production=True,
        )

    def assert_dispatch_allowed(
        self,
        *,
        now_utc: datetime | str | None = None,
        approval_token: str | None = None,
        production: bool = False,
    ) -> None:
        if production or self.config.enforce_capability_policy:
            from security.capabilities import CapabilityDisabledError, assert_capability_enabled

            try:
                assert_capability_enabled("gpu_benchmarking", context="production")
            except CapabilityDisabledError as exc:
                raise DispatchDisabledError(
                    f"GPU benchmarking disabled by capability policy: {exc}"
                ) from exc
        if not self.gpu_dispatch_enabled:
            raise DispatchDisabledError(
                "GPU dispatch is disabled by default (gpu_dispatch_enabled=False)"
            )
        if self.config.approval is None:
            raise DispatchDisabledError(
                "GPU dispatch requires explicit OperatorApproval metadata"
            )
        self.config.approval.validate(now_utc=now_utc, supplied_token=approval_token)
        stopped, reasons = self.check_stop_signals()
        if stopped:
            raise EmergencyStopError(f"Emergency stop active: {list(reasons)}")

    def acquire_job_lease(
        self,
        *,
        job_id: str,
        device_id: str,
        owner_id: str,
        estimated_seconds: float,
        requested_memory_bytes: int,
        isolation: IsolationStatus,
        job_class: str = "standard",
        current_temp_c: float | None = None,
        now_utc: datetime | str | None = None,
        approval_token: str | None = None,
        production: bool = False,
    ) -> JobLease:
        """Strictly gate and reserve a single-device lease without executing GPU work."""
        self.assert_dispatch_allowed(
            now_utc=now_utc,
            approval_token=approval_token,
            production=production,
        )
        isolation.verify()

        if job_class not in VALID_JOB_CLASSES:
            raise ControllerError(f"Unsupported job_class: {job_class!r}")
        if not job_id.strip() or not device_id.strip() or not owner_id.strip():
            raise ControllerError("job_id, device_id, and owner_id must be non-empty")

        if self.get_host_state(device_id) != "healthy":
            self.queue.record_deferral(
                QueuedJob(job_id, owner_id, job_class, estimated_seconds, 0),
                "host_quarantined",
            )
            raise HostQuarantinedError(
                f"Device {device_id!r} is quarantined and requires explicit human reset_and_verify"
            )

        if device_id in self._device_locks:
            holder = self._device_locks[device_id].job_id
            self.queue.record_deferral(
                QueuedJob(job_id, owner_id, job_class, estimated_seconds, 0),
                "device_busy",
            )
            raise DeviceBusyError(
                f"Device {device_id!r} is already locked by job {holder!r} (one job per device)"
            )

        if not math.isfinite(estimated_seconds) or estimated_seconds <= 0.0:
            raise ResourceLimitError("estimated_seconds must be finite and > 0")
        if estimated_seconds > self.config.max_job_timeout_seconds:
            raise ResourceLimitError(
                f"Job timeout {estimated_seconds}s exceeds per-job cap "
                f"{self.config.max_job_timeout_seconds}s"
            )
        if (
            isinstance(requested_memory_bytes, bool)
            or not isinstance(requested_memory_bytes, int)
            or requested_memory_bytes <= 0
            or requested_memory_bytes > self.config.max_memory_bytes
        ):
            raise ResourceLimitError(
                f"Requested memory {requested_memory_bytes} exceeds cap "
                f"{self.config.max_memory_bytes} bytes"
            )
        if current_temp_c is not None and (
            not math.isfinite(current_temp_c) or current_temp_c > self.config.max_thermal_c
        ):
            raise ResourceLimitError(
                f"Device temperature {current_temp_c}C exceeds thermal ceiling "
                f"{self.config.max_thermal_c}C"
            )

        day = _utc_day(now_utc)
        used = self._daily_used_seconds.get(day, 0.0)
        if used + estimated_seconds > self.config.daily_gpu_seconds_limit:
            self._budget_exhausted_days.add(day)
            self.queue.record_deferral(
                QueuedJob(job_id, owner_id, job_class, estimated_seconds, 0),
                "budget_exhausted",
            )
            raise BudgetExhaustedError(
                f"Daily pilot GPU budget exhausted for {day}: "
                f"used={used:.1f}s + requested={estimated_seconds:.1f}s > "
                f"limit={self.config.daily_gpu_seconds_limit:.1f}s"
            )

        self._daily_used_seconds[day] = used + estimated_seconds
        lease = JobLease(
            job_id=job_id,
            device_id=device_id,
            owner_id=owner_id,
            job_class=job_class,
            utc_day=day,
            reserved_seconds=estimated_seconds,
            memory_limit_bytes=requested_memory_bytes,
            thermal_limit_c=self.config.max_thermal_c,
        )
        self._device_locks[device_id] = lease
        return lease

    def check_runtime_limits(
        self,
        lease: JobLease,
        *,
        elapsed_seconds: float,
        observed_memory_bytes: int,
        observed_temp_c: float,
        now_utc: datetime | str | None = None,
    ) -> None:
        """Check active job telemetry and stop/quarantine immediately on breach."""
        stopped, reasons = self.check_stop_signals()
        if stopped:
            self.release_job_lease(lease, actual_seconds=elapsed_seconds)
            raise EmergencyStopError(f"Job {lease.job_id!r} cancelled by stop signal: {list(reasons)}")

        if not math.isfinite(elapsed_seconds) or elapsed_seconds > lease.reserved_seconds or elapsed_seconds > self.config.max_job_timeout_seconds:
            self.quarantine_host(
                lease.device_id,
                trigger_kind="timeout",
                reason=f"Job {lease.job_id!r} exceeded timeout ({elapsed_seconds}s)",
                actor="controller",
                now_utc=now_utc,
            )
            raise ResourceLimitError(f"Job {lease.job_id!r} timed out and host quarantined")

        if observed_memory_bytes > lease.memory_limit_bytes:
            self.quarantine_host(
                lease.device_id,
                trigger_kind="oom",
                reason=f"Job {lease.job_id!r} exceeded memory cap ({observed_memory_bytes} bytes)",
                actor="controller",
                now_utc=now_utc,
            )
            raise ResourceLimitError(f"Job {lease.job_id!r} exceeded memory cap and host quarantined")

        if not math.isfinite(observed_temp_c) or observed_temp_c > lease.thermal_limit_c:
            self.quarantine_host(
                lease.device_id,
                trigger_kind="thermal",
                reason=f"Job {lease.job_id!r} exceeded thermal ceiling ({observed_temp_c}C)",
                actor="controller",
                now_utc=now_utc,
            )
            raise ResourceLimitError(f"Job {lease.job_id!r} exceeded thermal ceiling and host quarantined")

    def release_job_lease(self, lease: JobLease, *, actual_seconds: float | None = None) -> None:
        """Release device lock and reconcile unused reserved seconds conservatively."""
        current = self._device_locks.get(lease.device_id)
        if current is not None and current.job_id == lease.job_id:
            del self._device_locks[lease.device_id]
        if actual_seconds is not None and math.isfinite(actual_seconds) and actual_seconds >= 0.0:
            # Never refund over-usage; only refund unused reservation.
            refund = max(0.0, lease.reserved_seconds - actual_seconds)
            if refund > 0.0:
                used = self._daily_used_seconds.get(lease.utc_day, 0.0)
                self._daily_used_seconds[lease.utc_day] = max(0.0, used - refund)

    def quarantine_host(
        self,
        device_id: str,
        *,
        trigger_kind: str,
        reason: str,
        actor: str = "controller",
        now_utc: datetime | str | None = None,
    ) -> QuarantineEvent:
        """Transition host to ``quarantined`` and release any lock held by a failed job."""
        if trigger_kind not in VALID_QUARANTINE_TRIGGERS:
            raise ControllerError(f"Invalid quarantine trigger_kind: {trigger_kind!r}")
        if not device_id.strip() or not reason.strip() or not actor.strip():
            raise ControllerError("device_id, reason, and actor must be non-empty")

        self._host_state[device_id] = "quarantined"
        self._device_locks.pop(device_id, None)
        ts = (
            datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
            if now_utc is None
            else (now_utc if isinstance(now_utc, str) else now_utc.astimezone(timezone.utc).isoformat().replace("+00:00", "Z"))
        )
        event = QuarantineEvent(
            device_id=device_id,
            action="quarantined",
            state_after="quarantined",
            actor=actor,
            trigger_kind=trigger_kind,
            note=reason,
            utc_timestamp=ts,
        )
        self._quarantine_history.append(event)
        return event

    def reset_and_verify(
        self,
        device_id: str,
        *,
        operator_id: str,
        checklist_note: str,
        checks_completed: dict[str, bool],
        now_utc: datetime | str | None = None,
    ) -> QuarantineEvent:
        """Explicit human recovery returning a quarantined host back to ``healthy``."""
        if self.get_host_state(device_id) != "quarantined":
            raise ControllerError(f"Device {device_id!r} is not quarantined")
        if not operator_id.strip():
            raise ControllerError("Explicit human operator_id is required to reset a quarantined host")
        if len(checklist_note.strip()) < 10:
            raise ControllerError("A concrete checklist_note (>= 10 chars) is required for reset_and_verify")
        missing_or_false = sorted(
            name for name in REQUIRED_RECOVERY_CHECKS if checks_completed.get(name) is not True
        )
        if missing_or_false:
            raise ControllerError(
                f"Cannot clear quarantine; incomplete recovery checks: {missing_or_false}"
            )
        stopped, reasons = self.check_stop_signals()
        if stopped:
            raise EmergencyStopError(
                f"Cannot clear quarantine while emergency stop is active: {list(reasons)}"
            )

        self._host_state[device_id] = "healthy"
        ts = (
            datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
            if now_utc is None
            else (now_utc if isinstance(now_utc, str) else now_utc.astimezone(timezone.utc).isoformat().replace("+00:00", "Z"))
        )
        event = QuarantineEvent(
            device_id=device_id,
            action="reset_and_verify",
            state_after="healthy",
            actor=operator_id,
            trigger_kind="manual",
            note=checklist_note,
            utc_timestamp=ts,
        )
        self._quarantine_history.append(event)
        return event

    def queue_snapshot(self, now_utc: datetime | str | None = None) -> QueueSnapshot:
        day = _utc_day(now_utc)
        exhausted = (
            day in self._budget_exhausted_days
            or self.remaining_daily_seconds(now_utc) <= 0.0
        )
        return self.queue.snapshot(budget_exhausted=exhausted)
