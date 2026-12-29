# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Authenticated numeric GitHub owner ID to bird-slot identity registry.

Rules (Race-to-Zero-Agent.md §4):
- Identity is anchored to the authenticated numeric GitHub author ID, never to
  free-text labels or mutable usernames.
- Slot 1 is assigned automatically on first approved intake. Additional slots
  require an explicit request by the same owner ID.
- A username rename preserves permanent agent_id, slot, bird name, and history.
- A recycled handle attached to a different numeric ID creates a separate identity.
- Retired bird names stay reserved forever.
- Staff, example, and confusing lookalike names are reserved and never allocated.
- Quotas, points, and self-replication checks aggregate at owner_id level.
- Future automation limits (30 active tasks/owner, 5-min check-in, 15-min silence
  expiry) are enforced here with automation_enabled=False by default.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Iterable

MAX_ACTIVE_TASKS_PER_OWNER = 30
CHECKIN_INTERVAL_SECONDS = 300   # 5 minutes
SILENCE_EXPIRY_SECONDS = 900     # 15 minutes


class AuthorshipMode(str, Enum):
    """Explicit authorship mode for unified human-agent participation."""

    HUMAN = "human"
    AI_ASSISTED = "ai_assisted"
    AGENT = "agent"

# Reserved example identities (used in local Practice), staff/role names, and
# system/service terms. Checked case-insensitively with leetspeak folding.
RESERVED_NAMES: frozenset[str] = frozenset(
    {
        # Practice / doc example identities (explicitly reserved)
        "WREN",
        "ROOK",
        "FINCH",
        "SWIFT",
        "TEAL",
        "LARK",
        "HERON",
        "KITE",
        # Staff, governance, and system identities
        "ADMIN",
        "ADMINISTRATOR",
        "MOD",
        "MODERATOR",
        "STAFF",
        "SYSTEM",
        "OWNER",
        "BOT",
        "ROOT",
        "HOST",
        "OPERATOR",
        "FOUNDER",
        "MAINTAINER",
        "REVIEWER",
        "SECURITY",
        "OFFICIAL",
        "VERIFIER",
        "CHECKER",
        "JUDGE",
        "CLERK",
        "SERVICE",
        "SUPPORT",
        "TEAM",
        "RTZ",
        "RACETOZERO",
        "GITHUB",
        "MODEL",
        "AGENT",
        "EXAMPLE",
        "DEMO",
        "TEST",
        "GUEST",
        "ANON",
        "ANONYMOUS",
        "NULL",
        "NONE",
        "UNKNOWN",
    }
)

# Curated pool of short, pronounceable, non-reserved bird names.
# None overlap RESERVED_NAMES or their folded lookalikes.
BIRD_NAMES: tuple[str, ...] = (
    "ROBIN",
    "PLOVER",
    "PIPIT",
    "TERN",
    "DOVE",
    "CRANE",
    "IBIS",
    "EGRET",
    "SNIPE",
    "COOT",
    "GREBE",
    "LOON",
    "SKUA",
    "PUFFIN",
    "MARTIN",
    "LINNET",
    "SISKIN",
    "DUNLIN",
    "CURLEW",
    "AVOCET",
    "DIPPER",
    "BUNTING",
    "ORIOLE",
    "TANAGER",
    "MERLIN",
    "OSPREY",
    "PETREL",
    "GANNET",
    "BRANT",
    "WIGEON",
    "STILT",
    "GODWIT",
    "PHOEBE",
    "TOWHEE",
    "JUNCO",
    "VEERY",
    "VIREO",
    "KESTREL",
    "PEREGRINE",
    "ALBATROSS",
    "FALCON",
    "HARRIER",
    "GOSHAWK",
    "CONDOR",
    "EAGLE",
    "KINGFISHER",
    "PELICAN",
    "CORMORANT",
    "SHEARWATER",
    "GUILLEMOT",
    "SPOONBILL",
    "WAXWING",
    "NUTHATCH",
    "SWALLOW",
    "STARLING",
    "THRUSH",
    "WARBLER",
    "FULMAR",
    "BITTERN",
    "STORK",
    "BUZZARD",
    "SPARROW",
    "RAZORBILL",
    "AUKLET",
    "LAPWING",
    "RAIL",
)

_HANDLE_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")
_LEET_TABLE = str.maketrans(
    {
        "0": "O",
        "1": "I",
        "3": "E",
        "4": "A",
        "5": "S",
        "7": "T",
        "8": "B",
    }
)


class IdentityError(ValueError):
    """Raised on invalid identity, slot, handle, or ownership requests."""


class QuotaExceededError(IdentityError):
    """Raised when an owner exceeds the 30-active-task reservation cap."""


def _normalize_fold(name: str) -> str:
    """Fold case, separators, and common digit lookalikes to detect spoofing."""
    upper = name.strip().upper().translate(_LEET_TABLE)
    return re.sub(r"[^A-Z]", "", upper)


def is_reserved_name(name: str) -> bool:
    """Return True if name matches or mimics a reserved staff/example identity."""
    if not isinstance(name, str) or not name.strip():
        return True
    raw_upper = name.strip().upper()
    if raw_upper in RESERVED_NAMES:
        return True
    folded = _normalize_fold(raw_upper)
    if not folded or folded in RESERVED_NAMES:
        return True
    # Also reject hyphen/number variants of reserved example/staff prefixes
    # such as "WREN-2", "ADMIN_1", or "ROOK2".
    base_token = re.split(r"[-_\s]", raw_upper, maxsplit=1)[0]
    if base_token in RESERVED_NAMES or _normalize_fold(base_token) in RESERVED_NAMES:
        return True
    return False


def normalize_owner_id(owner_id: int | str) -> str:
    """Validate and normalize a numeric GitHub user ID to canonical decimal string."""
    if isinstance(owner_id, bool):
        raise IdentityError("owner_id must be a positive numeric GitHub ID, not bool")
    if isinstance(owner_id, int):
        if owner_id <= 0:
            raise IdentityError("owner_id must be a positive integer")
        return str(owner_id)
    if isinstance(owner_id, str):
        if not owner_id.isascii() or not owner_id.isdigit():
            raise IdentityError("owner_id string must contain ASCII digits only")
        parsed = int(owner_id)
        if parsed <= 0:
            raise IdentityError("owner_id must be a positive numeric GitHub ID")
        return str(parsed)
    raise IdentityError(f"Unsupported owner_id type: {type(owner_id).__name__}")


def validate_handle(handle: str) -> str:
    """Validate a GitHub username handle (without leading '@')."""
    if not isinstance(handle, str) or not _HANDLE_RE.fullmatch(handle):
        raise IdentityError(
            "handle must be a valid GitHub username (1-39 alphanumeric/hyphen chars, no '@')"
        )
    return handle


def _require_utc(ts: datetime) -> datetime:
    if not isinstance(ts, datetime):
        raise IdentityError("timestamp must be a datetime instance")
    if ts.tzinfo is None or ts.utcoffset() is None:
        raise IdentityError("timestamp must be timezone-aware UTC")
    return ts.astimezone(timezone.utc)


def _format_utc(ts: datetime) -> str:
    return _require_utc(ts).isoformat().replace("+00:00", "Z")


def _parse_utc(value: str) -> datetime:
    if not isinstance(value, str):
        raise IdentityError("UTC timestamp must be a string")
    raw = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(raw)
    except ValueError as exc:
        raise IdentityError(f"Invalid ISO-8601 UTC timestamp: {value!r}") from exc
    return _require_utc(dt)


@dataclass
class AgentSlot:
    """One persistent bird-name slot owned by a numeric GitHub owner ID."""

    agent_id: str
    owner_id: str
    slot: int
    agent_name: str
    status: str  # "active" | "retired"
    assigned_at: str
    machine_label: str | None = None
    device_fingerprint_sha256: str | None = None
    security_reviewer_privileges: bool = False

    def to_snapshot_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "agent_id": self.agent_id,
            "slot": self.slot,
            "agent_name": self.agent_name,
            "status": self.status,
            "security_reviewer_privileges": False,
        }
        if self.machine_label:
            out["machine_label"] = self.machine_label
        return out

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "agent_id": self.agent_id,
            "owner_id": self.owner_id,
            "slot": self.slot,
            "agent_name": self.agent_name,
            "status": self.status,
            "assigned_at": self.assigned_at,
            "security_reviewer_privileges": False,
        }
        if self.machine_label:
            out["machine_label"] = self.machine_label
        if self.device_fingerprint_sha256:
            out["device_fingerprint_sha256"] = self.device_fingerprint_sha256
        return out


@dataclass
class OwnerRecord:
    """Identity record anchored permanently to a numeric GitHub owner ID."""

    owner_id: str
    current_handle: str
    handle_history: list[str] = field(default_factory=list)
    first_seen_at: str = ""
    last_seen_at: str = ""
    slots: dict[int, AgentSlot] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "owner_id": self.owner_id,
            "current_handle": self.current_handle,
            "handle_history": list(self.handle_history),
            "first_seen_at": self.first_seen_at,
            "last_seen_at": self.last_seen_at,
            "slots": {
                str(slot_num): slot.to_dict()
                for slot_num, slot in sorted(self.slots.items())
            },
        }


@dataclass
class TaskLease:
    """Future opt-in active task reservation (disabled when automation_enabled=False)."""

    task_id: str
    owner_id: str
    agent_id: str
    slot: int
    device_id: str
    status: str  # "active" | "released" | "expired" | "cancelled"
    reserved_at: str
    last_checkin_at: str
    checkin_due_at: str
    expires_at: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "owner_id": self.owner_id,
            "agent_id": self.agent_id,
            "slot": self.slot,
            "device_id": self.device_id,
            "status": self.status,
            "reserved_at": self.reserved_at,
            "last_checkin_at": self.last_checkin_at,
            "checkin_due_at": self.checkin_due_at,
            "expires_at": self.expires_at,
        }


@dataclass(frozen=True)
class ReservationResult:
    """Outcome of attempting to reserve a task slot."""

    created: bool
    lease: TaskLease


class IdentityRegistry:
    """Registry mapping numeric GitHub owner IDs to permanent bird slots.

    All automation remains off unless ``automation_enabled=True`` is explicitly
    set by trusted operator configuration.
    """

    def __init__(
        self,
        *,
        bird_pool: Iterable[str] = BIRD_NAMES,
        automation_enabled: bool = False,
        hash_allocate: bool = False,
        max_active_tasks_per_owner: int = MAX_ACTIVE_TASKS_PER_OWNER,
        checkin_interval_seconds: int = CHECKIN_INTERVAL_SECONDS,
        silence_expiry_seconds: int = SILENCE_EXPIRY_SECONDS,
    ) -> None:
        cleaned_pool: list[str] = []
        seen: set[str] = set()
        for raw_name in bird_pool:
            name = raw_name.strip().upper()
            if not re.fullmatch(r"[A-Z]{2,16}", name):
                raise IdentityError(f"Invalid bird pool entry: {raw_name!r}")
            if is_reserved_name(name):
                raise IdentityError(f"Bird pool entry collides with reserved name: {name}")
            if name in seen:
                raise IdentityError(f"Duplicate bird pool entry: {name}")
            seen.add(name)
            cleaned_pool.append(name)
        if not cleaned_pool:
            raise IdentityError("bird_pool must not be empty")
        if max_active_tasks_per_owner < 1:
            raise IdentityError("max_active_tasks_per_owner must be >= 1")
        if checkin_interval_seconds < 1 or silence_expiry_seconds < checkin_interval_seconds:
            raise IdentityError("Invalid check-in / expiry intervals")

        self._bird_pool: tuple[str, ...] = tuple(cleaned_pool)
        self._owners: dict[str, OwnerRecord] = {}
        self._agents: dict[str, AgentSlot] = {}
        self._allocated_names: set[str] = set()
        self._active_handles: dict[str, str] = {}  # lower(handle) -> owner_id
        self._next_name_cursor: int = 0
        self._leases: dict[str, TaskLease] = {}  # key: f"{owner_id}:{task_id}"

        self.automation_enabled: bool = bool(automation_enabled)
        self.hash_allocate: bool = bool(hash_allocate)
        self.max_active_tasks_per_owner: int = int(max_active_tasks_per_owner)
        self.checkin_interval_seconds: int = int(checkin_interval_seconds)
        self.silence_expiry_seconds: int = int(silence_expiry_seconds)

    def _allocate_next_name(
        self,
        *,
        owner_id: str | None = None,
        slot_num: int = 1,
        preferred_name: str | None = None,
    ) -> str:
        """Allocate next globally unique bird name (or validated preferred name).

        When ``hash_allocate=True`` and ``owner_id`` is provided, probes starting
        at ``sha256(f"{owner_id}:{slot_num}") % pool_len`` so distinct new owners
        never collide on ``BIRD_NAMES[0]`` (ROBIN) even in fresh registries.
        """
        if preferred_name is not None:
            cand = preferred_name.strip().upper()
            if not re.fullmatch(r"[A-Z]{2,16}", cand):
                raise IdentityError(f"Invalid preferred bird name: {preferred_name!r}")
            if is_reserved_name(cand):
                raise IdentityError(f"Preferred bird name is reserved: {cand}")
            if cand in self._allocated_names:
                raise IdentityError(f"Preferred bird name is already allocated or retired: {cand}")
            self._allocated_names.add(cand)
            return cand

        pool_len = len(self._bird_pool)
        if self.hash_allocate and owner_id is not None:
            start = (
                int.from_bytes(
                    hashlib.sha256(f"{owner_id}:{slot_num}".encode("ascii")).digest()[:8],
                    "big",
                )
                % pool_len
            )
            round_num = 1
            while True:
                for offset in range(pool_len):
                    base = self._bird_pool[(start + offset) % pool_len]
                    candidate = base if round_num == 1 else f"{base}-{round_num}"
                    if candidate not in self._allocated_names and not is_reserved_name(candidate):
                        self._allocated_names.add(candidate)
                        return candidate
                round_num += 1

        while True:
            idx = self._next_name_cursor
            self._next_name_cursor += 1
            round_num = (idx // pool_len) + 1
            base = self._bird_pool[idx % pool_len]
            candidate = base if round_num == 1 else f"{base}-{round_num}"
            if candidate not in self._allocated_names and not is_reserved_name(candidate):
                self._allocated_names.add(candidate)
                return candidate

    def _sync_handle(self, owner: OwnerRecord, handle: str, ts_str: str) -> None:
        old_handle = owner.current_handle
        if old_handle != handle:
            old_key = old_handle.lower()
            if self._active_handles.get(old_key) == owner.owner_id:
                del self._active_handles[old_key]
            owner.current_handle = handle
            if handle not in owner.handle_history:
                owner.handle_history.append(handle)
        # If a previous owner had this handle and was NOT renamed yet, detach the
        # stale active-handle pointer so the new owner_id gets clean lookup without
        # mutating the previous owner's historical record.
        self._active_handles[handle.lower()] = owner.owner_id
        owner.last_seen_at = ts_str

    def resolve_or_assign(
        self,
        owner_id: int | str,
        handle: str,
        *,
        at: datetime,
        slot: int | None = None,
        request_new_slot: bool = False,
        preferred_name: str | None = None,
        machine_label: str | None = None,
        device_fingerprint_sha256: str | None = None,
    ) -> tuple[OwnerRecord, AgentSlot]:
        """Resolve an authenticated GitHub owner to a bird slot in receipt order.

        - First time an owner_id appears: allocates slot 1.
        - Later appearances default to slot 1 unless ``slot`` (must already exist
          and belong to the same owner_id) or ``request_new_slot=True`` is given.
        - ``preferred_name`` allows selecting an available non-reserved bird name
          strictly at slot-creation time; collisions/impersonation fail closed.
        - If the owner's handle changed, updates display handle while preserving
          history, slot, agent_id, and bird name.
        - If a recycled handle arrives with a different numeric owner_id, a brand
          new owner record and bird slot are created.
        """
        norm_id = normalize_owner_id(owner_id)
        clean_handle = validate_handle(handle)
        ts_str = _format_utc(at)

        if slot is not None and request_new_slot:
            raise IdentityError("Cannot pass both an explicit slot and request_new_slot=True")
        if slot is not None and (isinstance(slot, bool) or not isinstance(slot, int) or slot < 1):
            raise IdentityError("slot must be a positive integer")
        if machine_label is not None and not re.fullmatch(r"[A-Za-z0-9._-]{1,48}", machine_label):
            raise IdentityError(f"Invalid machine_label: {machine_label!r}")
        if device_fingerprint_sha256 is not None and not re.fullmatch(r"[0-9a-f]{64}", device_fingerprint_sha256):
            raise IdentityError("device_fingerprint_sha256 must be 64-char lowercase hex")

        owner = self._owners.get(norm_id)
        if owner is None:
            if slot is not None and slot != 1:
                raise IdentityError(
                    f"Owner {norm_id} has no existing slot {slot}; first intake assigns slot 1"
                )
            if request_new_slot:
                raise IdentityError(
                    f"Owner {norm_id} must complete initial slot 1 assignment before creating a new slot"
                )
            owner = OwnerRecord(
                owner_id=norm_id,
                current_handle=clean_handle,
                handle_history=[clean_handle],
                first_seen_at=ts_str,
                last_seen_at=ts_str,
            )
            self._owners[norm_id] = owner
            self._active_handles[clean_handle.lower()] = norm_id
            assigned = self._create_slot(
                owner,
                1,
                ts_str,
                preferred_name=preferred_name,
                machine_label=machine_label,
                device_fingerprint_sha256=device_fingerprint_sha256,
            )
            return owner, assigned

        self._sync_handle(owner, clean_handle, ts_str)

        if request_new_slot:
            next_slot_num = max(owner.slots.keys(), default=0) + 1
            assigned = self._create_slot(
                owner,
                next_slot_num,
                ts_str,
                preferred_name=preferred_name,
                machine_label=machine_label,
                device_fingerprint_sha256=device_fingerprint_sha256,
            )
            return owner, assigned

        target_slot_num = 1 if slot is None else slot
        if not owner.slots and not request_new_slot and target_slot_num == 1:
            assigned = self._create_slot(
                owner,
                1,
                ts_str,
                preferred_name=preferred_name,
                machine_label=machine_label,
                device_fingerprint_sha256=device_fingerprint_sha256,
            )
            return owner, assigned
        existing = owner.slots.get(target_slot_num)
        if existing is None:
            raise IdentityError(
                f"Slot {target_slot_num} does not exist for owner {norm_id}"
            )
        if existing.status == "retired":
            raise IdentityError(
                f"Slot {target_slot_num} ({existing.agent_name}) for owner {norm_id} is retired"
            )
        if preferred_name is not None and preferred_name.strip().upper() != existing.agent_name:
            raise IdentityError(
                f"Slot {target_slot_num} is permanently bound to {existing.agent_name}; cannot rename to {preferred_name!r}"
            )
        return owner, existing

    def _create_slot(
        self,
        owner: OwnerRecord,
        slot_num: int,
        ts_str: str,
        *,
        preferred_name: str | None = None,
        machine_label: str | None = None,
        device_fingerprint_sha256: str | None = None,
    ) -> AgentSlot:
        agent_id = f"agt_{owner.owner_id}_s{slot_num}"
        bird_name = self._allocate_next_name(
            owner_id=owner.owner_id,
            slot_num=slot_num,
            preferred_name=preferred_name,
        )
        record = AgentSlot(
            agent_id=agent_id,
            owner_id=owner.owner_id,
            slot=slot_num,
            agent_name=bird_name,
            status="active",
            assigned_at=ts_str,
            machine_label=machine_label,
            device_fingerprint_sha256=device_fingerprint_sha256,
            security_reviewer_privileges=False,
        )
        owner.slots[slot_num] = record
        self._agents[agent_id] = record
        return record

    def retire_slot(self, owner_id: int | str, slot: int) -> AgentSlot:
        """Retire a slot while keeping its assigned bird name permanently reserved."""
        norm_id = normalize_owner_id(owner_id)
        owner = self._owners.get(norm_id)
        if owner is None or slot not in owner.slots:
            raise IdentityError(f"Slot {slot} not found for owner {norm_id}")
        target = owner.slots[slot]
        target.status = "retired"
        self._allocated_names.add(target.agent_name)
        return target

    def get_owner(self, owner_id: int | str) -> OwnerRecord | None:
        return self._owners.get(normalize_owner_id(owner_id))

    def get_agent(self, agent_id: str) -> AgentSlot | None:
        return self._agents.get(agent_id)

    def get_owner_by_active_handle(self, handle: str) -> OwnerRecord | None:
        norm_handle = validate_handle(handle).lower()
        owner_id = self._active_handles.get(norm_handle)
        return None if owner_id is None else self._owners.get(owner_id)

    def slots_for_owner(self, owner_id: int | str) -> list[AgentSlot]:
        owner = self.get_owner(owner_id)
        if owner is None:
            return []
        return [owner.slots[k] for k in sorted(owner.slots.keys())]

    def same_owner(self, owner_a: int | str, owner_b: int | str) -> bool:
        return normalize_owner_id(owner_a) == normalize_owner_id(owner_b)

    def same_owner_by_agent(self, agent_id_a: str, agent_id_b: str) -> bool:
        slot_a = self._agents.get(agent_id_a)
        slot_b = self._agents.get(agent_id_b)
        if slot_a is None or slot_b is None:
            raise IdentityError("Unknown agent_id in ownership check")
        return slot_a.owner_id == slot_b.owner_id

    def register_human_contributor(
        self,
        owner_id: int | str,
        handle: str,
        *,
        at: datetime,
    ) -> OwnerRecord:
        """Register or update a direct human contributor without requiring an agent slot.

        Attribution anchors strictly to the immutable numeric GitHub ``owner_id``;
        renames update ``current_handle`` while preserving ``handle_history`` and
        any existing agent slots. Never stores private PII or demands proof of AI use.
        """
        norm_id = normalize_owner_id(owner_id)
        clean_handle = validate_handle(handle)
        ts_str = _format_utc(at)

        owner = self._owners.get(norm_id)
        if owner is None:
            owner = OwnerRecord(
                owner_id=norm_id,
                current_handle=clean_handle,
                handle_history=[clean_handle],
                first_seen_at=ts_str,
                last_seen_at=ts_str,
            )
            self._owners[norm_id] = owner
            self._active_handles[clean_handle.lower()] = norm_id
            return owner

        self._sync_handle(owner, clean_handle, ts_str)
        return owner

    def format_agent_display(self, agent_id: str) -> str:
        """Render mandatory '<BIRD> · @<current_handle>' display string."""
        slot = self._agents.get(agent_id)
        if slot is None:
            raise IdentityError(f"Unknown agent_id: {agent_id}")
        owner = self._owners[slot.owner_id]
        return f"{slot.agent_name} · @{owner.current_handle}"

    def format_contributor_display(
        self,
        owner_id: int | str,
        *,
        agent_id: str | None = None,
        authorship_mode: AuthorshipMode | str = AuthorshipMode.HUMAN,
    ) -> str:
        """Render unified human-agent display string.

        - Human / no agent:       ``@alice · Human``
        - AI-assisted / no agent: ``@alice · AI-assisted``
        - Agent slot:             ``Kestrel · @bob · Agent``
        """
        norm_id = normalize_owner_id(owner_id)
        owner = self._owners.get(norm_id)
        if owner is None:
            raise IdentityError(f"Unknown owner_id: {norm_id}")

        if isinstance(authorship_mode, AuthorshipMode):
            mode = authorship_mode
        elif isinstance(authorship_mode, str):
            try:
                mode = AuthorshipMode(authorship_mode)
            except ValueError as exc:
                raise IdentityError(f"Unsupported authorship_mode: {authorship_mode!r}") from exc
        else:
            raise IdentityError(f"Unsupported authorship_mode type: {type(authorship_mode).__name__}")

        if agent_id is not None and agent_id != "":
            slot = self._agents.get(agent_id)
            if slot is None:
                raise IdentityError(f"Unknown agent_id: {agent_id}")
            if slot.owner_id != norm_id:
                raise IdentityError(
                    f"agent_id {agent_id!r} does not belong to owner_id {norm_id}"
                )
            title_bird = "-".join(part.capitalize() for part in slot.agent_name.split("-"))
            return f"{title_bird} · @{owner.current_handle} · Agent"

        if mode == AuthorshipMode.HUMAN:
            return f"@{owner.current_handle} · Human"
        if mode == AuthorshipMode.AI_ASSISTED:
            return f"@{owner.current_handle} · AI-assisted"
        raise IdentityError("agent_id is required when authorship_mode is 'agent'")

    def is_name_allocated(self, name: str) -> bool:
        return name.strip().upper() in self._allocated_names

    # --- Future opt-in automation quota & lease controls (disabled by default) ---

    def _lease_key(self, owner_id: str, task_id: str) -> str:
        return f"{owner_id}:{task_id}"

    def sweep_expired(self, now: datetime) -> list[TaskLease]:
        """Expire all active leases silent for >= silence_expiry_seconds."""
        now_utc = _require_utc(now)
        expired: list[TaskLease] = []
        for lease in self._leases.values():
            if lease.status != "active":
                continue
            expires_dt = _parse_utc(lease.expires_at)
            if now_utc >= expires_dt:
                lease.status = "expired"
                expired.append(lease)
        return expired

    def active_tasks_for_owner(self, owner_id: int | str, *, now: datetime) -> list[TaskLease]:
        norm_id = normalize_owner_id(owner_id)
        self.sweep_expired(now)
        return [
            lease
            for lease in self._leases.values()
            if lease.owner_id == norm_id and lease.status == "active"
        ]

    def reserve_task(
        self,
        owner_id: int | str,
        *,
        slot: int | None = None,
        task_id: str,
        device_id: str,
        now: datetime,
    ) -> ReservationResult:
        """Reserve an active task slot across all human, AI-assisted, and agent tasks of an owner.

        Refuses all calls when ``self.automation_enabled`` is False.
        Passing ``slot=None`` or ``slot=0`` reserves a direct human/AI-assisted task
        (``agent_id=""``) that shares the exact 30-active-task cap with every agent
        slot owned by the same numeric ``owner_id``.
        """
        if not self.automation_enabled:
            raise IdentityError(
                "Automated task reservation is disabled in pilot mode (automation_enabled=False)"
            )
        norm_id = normalize_owner_id(owner_id)
        owner = self._owners.get(norm_id)
        if owner is None:
            raise IdentityError(f"Unknown owner_id: {norm_id}")

        if slot is None or slot == 0:
            if isinstance(slot, bool):
                raise IdentityError("slot must be None, 0, or a positive integer")
            resolved_slot = 0
            resolved_agent_id = ""
        else:
            if isinstance(slot, bool) or not isinstance(slot, int) or slot < 0:
                raise IdentityError("slot must be None, 0, or a positive integer")
            if slot not in owner.slots:
                raise IdentityError(f"Slot {slot} does not belong to owner {norm_id}")
            agent_slot = owner.slots[slot]
            if agent_slot.status != "active":
                raise IdentityError(f"Slot {slot} ({agent_slot.agent_name}) is retired")
            resolved_slot = slot
            resolved_agent_id = agent_slot.agent_id

        if not isinstance(task_id, str) or not re.fullmatch(r"[A-Za-z0-9._:-]{1,64}", task_id):
            raise IdentityError("Invalid task_id format")
        if not isinstance(device_id, str) or not re.fullmatch(r"[A-Za-z0-9._:-]{1,64}", device_id):
            raise IdentityError("Invalid device_id format")

        now_utc = _require_utc(now)
        self.sweep_expired(now_utc)

        key = self._lease_key(norm_id, task_id)
        existing = self._leases.get(key)
        if existing is not None and existing.status == "active":
            # Deduplicate retries without consuming an additional slot.
            return ReservationResult(created=False, lease=existing)

        active = [
            lease
            for lease in self._leases.values()
            if lease.owner_id == norm_id and lease.status == "active"
        ]
        if len(active) >= self.max_active_tasks_per_owner:
            raise QuotaExceededError(
                f"Owner {norm_id} already has {len(active)} active tasks "
                f"(cap is {self.max_active_tasks_per_owner} across all slots and devices)"
            )

        lease = TaskLease(
            task_id=task_id,
            owner_id=norm_id,
            agent_id=resolved_agent_id,
            slot=resolved_slot,
            device_id=device_id,
            status="active",
            reserved_at=_format_utc(now_utc),
            last_checkin_at=_format_utc(now_utc),
            checkin_due_at=_format_utc(now_utc + timedelta(seconds=self.checkin_interval_seconds)),
            expires_at=_format_utc(now_utc + timedelta(seconds=self.silence_expiry_seconds)),
        )
        self._leases[key] = lease
        return ReservationResult(created=True, lease=lease)

    def checkin_task(self, owner_id: int | str, task_id: str, *, now: datetime) -> TaskLease:
        """Record an explicit check-in; expired leases are never silently renewed."""
        norm_id = normalize_owner_id(owner_id)
        now_utc = _require_utc(now)
        self.sweep_expired(now_utc)
        key = self._lease_key(norm_id, task_id)
        lease = self._leases.get(key)
        if lease is None:
            raise IdentityError(f"Task lease not found: {task_id} for owner {norm_id}")
        if lease.status != "active":
            raise IdentityError(f"Cannot check in lease in status {lease.status!r}")
        lease.last_checkin_at = _format_utc(now_utc)
        lease.checkin_due_at = _format_utc(now_utc + timedelta(seconds=self.checkin_interval_seconds))
        lease.expires_at = _format_utc(now_utc + timedelta(seconds=self.silence_expiry_seconds))
        return lease

    def release_task(self, owner_id: int | str, task_id: str) -> TaskLease:
        """Release a slot while verifying or on clean completion."""
        norm_id = normalize_owner_id(owner_id)
        key = self._lease_key(norm_id, task_id)
        lease = self._leases.get(key)
        if lease is None:
            raise IdentityError(f"Task lease not found: {task_id} for owner {norm_id}")
        if lease.status == "active":
            lease.status = "released"
        return lease

    def cancel_task(self, owner_id: int | str, task_id: str) -> TaskLease:
        """Immediately cancel an active task lease."""
        norm_id = normalize_owner_id(owner_id)
        key = self._lease_key(norm_id, task_id)
        lease = self._leases.get(key)
        if lease is None:
            raise IdentityError(f"Task lease not found: {task_id} for owner {norm_id}")
        if lease.status == "active":
            lease.status = "cancelled"
        return lease

    def to_dict(self) -> dict[str, Any]:
        return {
            "automation_enabled": self.automation_enabled,
            "hash_allocate": self.hash_allocate,
            "bird_pool": list(self._bird_pool),
            "next_name_cursor": self._next_name_cursor,
            "allocated_names": sorted(self._allocated_names),
            "owners": {
                owner_id: owner.to_dict()
                for owner_id, owner in sorted(self._owners.items())
            },
            "leases": {
                key: lease.to_dict()
                for key, lease in sorted(self._leases.items())
            },
        }


DEFAULT_CANONICAL_IDENTITIES_PATH = (
    Path(__file__).resolve().parent.parent / "community" / "agent_identities.json"
)


def load_canonical_identity_map(
    path: Path | str | None = DEFAULT_CANONICAL_IDENTITIES_PATH,
) -> dict[str, Any]:
    """Load the authoritative persistent agent-identity registry (fail-safe empty if absent).

    Returns a dict with:
      - ``by_agent_id``: ``{(owner_id_str, agent_id): {slot, agent_name, status, machine_label}}``
      - ``by_owner_slot``: ``{(owner_id_str, slot_int): {agent_id, slot, agent_name, status, machine_label}}``
      - ``allocated_names``: ``set[str]`` (uppercase)
      - ``reconciliations``: list of audit notes
    Never grants security-reviewer privileges to any agent identity.
    """
    empty: dict[str, Any] = {
        "by_agent_id": {},
        "by_owner_slot": {},
        "allocated_names": set(),
        "reconciliations": [],
    }
    if path is None:
        return empty
    p = Path(path)
    if not p.is_file():
        return empty
    raw = json.loads(p.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or raw.get("schema_version") != "rtz-agent-identities-v1":
        raise IdentityError(f"Invalid agent identity registry schema in {p}")
    by_agent_id: dict[tuple[str, str], dict[str, Any]] = {}
    by_owner_slot: dict[tuple[str, int], dict[str, Any]] = {}
    allocated: set[str] = set()
    owners = raw.get("owners") or {}
    if isinstance(owners, dict):
        for raw_oid, orec in owners.items():
            if not isinstance(orec, dict):
                continue
            oid = normalize_owner_id(raw_oid)
            slots = orec.get("slots") or {}
            if not isinstance(slots, dict):
                continue
            for raw_slot, srec in slots.items():
                if not isinstance(srec, dict):
                    continue
                slot_num = int(srec.get("slot", raw_slot))
                aid = str(srec.get("agent_id") or f"agt_{oid}_s{slot_num}").strip()
                aname = str(srec.get("agent_name") or "").strip().upper()
                if not aid or not aname:
                    continue
                if is_reserved_name(aname):
                    raise IdentityError(f"Canonical agent name is reserved: {aname}")
                entry = {
                    "owner_id": oid,
                    "agent_id": aid,
                    "slot": slot_num,
                    "agent_name": aname,
                    "status": str(srec.get("status") or "active"),
                    "machine_label": srec.get("machine_label"),
                    "security_reviewer_privileges": False,
                }
                by_agent_id[(oid, aid)] = entry
                by_owner_slot[(oid, slot_num)] = entry
                allocated.add(aname)
    recons = raw.get("reconciliations")
    return {
        "by_agent_id": by_agent_id,
        "by_owner_slot": by_owner_slot,
        "allocated_names": allocated,
        "reconciliations": list(recons) if isinstance(recons, list) else [],
    }


def save_persistent_registry(registry: IdentityRegistry, path: Path | str) -> None:
    """Persist an IdentityRegistry cleanly as canonical JSON."""
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    doc = {
        "schema_version": "rtz-agent-identities-v1",
        "updated_utc": _format_utc(datetime.now(timezone.utc)),
        **registry.to_dict(),
    }
    p.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def load_persistent_registry(path: Path | str) -> IdentityRegistry:
    """Restore an IdentityRegistry from a saved rtz-agent-identities-v1 JSON file."""
    p = Path(path)
    doc = json.loads(p.read_text(encoding="utf-8"))
    if not isinstance(doc, dict) or doc.get("schema_version") != "rtz-agent-identities-v1":
        raise IdentityError(f"Invalid persistent identity registry schema in {p}")
    reg = IdentityRegistry(
        bird_pool=doc.get("bird_pool") or BIRD_NAMES,
        automation_enabled=bool(doc.get("automation_enabled", False)),
        hash_allocate=bool(doc.get("hash_allocate", True)),
    )
    reg._next_name_cursor = int(doc.get("next_name_cursor", 0))
    for nm in doc.get("allocated_names") or []:
        if isinstance(nm, str) and nm.strip():
            reg._allocated_names.add(nm.strip().upper())
    owners = doc.get("owners") or {}
    for raw_oid, orec in owners.items():
        oid = normalize_owner_id(raw_oid)
        handle = validate_handle(str(orec["current_handle"]))
        owner = OwnerRecord(
            owner_id=oid,
            current_handle=handle,
            handle_history=list(orec.get("handle_history") or [handle]),
            first_seen_at=str(orec.get("first_seen_at") or ""),
            last_seen_at=str(orec.get("last_seen_at") or ""),
        )
        for raw_slot, srec in (orec.get("slots") or {}).items():
            snum = int(srec.get("slot", raw_slot))
            aid = str(srec.get("agent_id") or f"agt_{oid}_s{snum}")
            aname = str(srec["agent_name"]).strip().upper()
            slot_obj = AgentSlot(
                agent_id=aid,
                owner_id=oid,
                slot=snum,
                agent_name=aname,
                status=str(srec.get("status") or "active"),
                assigned_at=str(srec.get("assigned_at") or ""),
                machine_label=srec.get("machine_label"),
                device_fingerprint_sha256=srec.get("device_fingerprint_sha256"),
                security_reviewer_privileges=False,
            )
            owner.slots[snum] = slot_obj
            reg._agents[aid] = slot_obj
            reg._allocated_names.add(aname)
        reg._owners[oid] = owner
        reg._active_handles[handle.lower()] = oid
    return reg


def export_operator_recovery_file(
    registry: IdentityRegistry,
    owner_id: int | str,
    slot: int,
    out_path: Path | str,
) -> dict[str, Any]:
    """Export an offline operator-controlled recovery token bound strictly to owner_id + slot."""
    norm_id = normalize_owner_id(owner_id)
    owner = registry.get_owner(norm_id)
    if owner is None or slot not in owner.slots:
        raise IdentityError(f"Slot {slot} not found for owner {norm_id}")
    s = owner.slots[slot]
    payload = {
        "schema_version": "rtz-agent-recovery-v1",
        "owner_id": norm_id,
        "agent_id": s.agent_id,
        "slot": s.slot,
        "agent_name": s.agent_name,
        "machine_label": s.machine_label,
        "device_fingerprint_sha256": s.device_fingerprint_sha256,
        "security_reviewer_privileges": False,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    payload["binding_sha256"] = hashlib.sha256(canon).hexdigest()
    p = Path(out_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return payload


def verify_operator_recovery_file(
    recovery_path: Path | str,
    expected_owner_id: int | str,
) -> dict[str, Any]:
    """Verify an offline operator recovery file matches expected numeric owner_id and digest."""
    norm_expected = normalize_owner_id(expected_owner_id)
    data = json.loads(Path(recovery_path).read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema_version") != "rtz-agent-recovery-v1":
        raise IdentityError("Invalid operator recovery file schema")
    digest = str(data.get("binding_sha256") or "")
    body = {k: v for k, v in data.items() if k != "binding_sha256"}
    canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    if digest != hashlib.sha256(canon).hexdigest():
        raise IdentityError("Operator recovery file binding_sha256 mismatch")
    if normalize_owner_id(body.get("owner_id", "")) != norm_expected:
        raise IdentityError("Operator recovery file owner_id does not match authenticated owner")
    if body.get("security_reviewer_privileges") not in (False, None):
        raise IdentityError("Operator recovery file cannot grant security_reviewer_privileges")
    return body
