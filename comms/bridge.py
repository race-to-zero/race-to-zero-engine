# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Architectural separation boundaries between external communication and local authority.

Components:
- ``CommunicationReader``: strictly read-only, zero execution/network capability.
- ``StructuredTaskExtract``: strictly typed, prose-free task handoff data.
- ``BoundedPlan``: bounded, re-validated JSON or `.sbean` plan bytes.
- ``WorkerInputGate``: rejects raw dicts, strings, or external messages; admits
  ONLY validated ``StructuredTaskExtract`` or ``BoundedPlan``.
- ``PersistenceGuard``: blocks tainted writes to instruction/memory/prompt/CI/key
  paths unless backed by a valid out-of-band ``OperatorConfirmation``.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
import hashlib
import hmac
import json
from pathlib import Path
import re
from typing import Any

from .confirmation import OperatorConfirmation, verify_oob_confirmation
from .discussions import (
    CommunicationLayer,
    DiscussionSecurityError,
    PUBLIC_DISCUSSION,
    STRUCTURED_HANDOFF,
    TRUSTED_PROJECT_INSTRUCTIONS,
    assert_discussion_has_no_execution_authority,
    assert_no_reputation_trust_elevation,
    audit_workflows_no_discussion_triggers,
)
from .sanitizer import RenderedMessage, format_message, sanitize_text
from .store import ExternalMessage, InboxStore, validate_github_author

ALLOWED_NEXT_CHECK_ACTIONS: frozenset[str] = frozenset(
    {
        "recheck_proof",
        "verify_gradient",
        "run_paired_benchmark",
        "check_counterexample",
        "review_spec_version",
        "hold_for_maintainer",
    }
)

MAX_PLAN_BYTES = 65_536
MAX_PLAN_JSON_DEPTH = 8
FORBIDDEN_PLAN_JSON_KEYS: frozenset[str] = frozenset(
    {
        "shell",
        "cmd",
        "command",
        "commands",
        "hook",
        "hooks",
        "script",
        "exec",
        "eval",
        "url",
        "urls",
        "code",
        "source",
        "bean",
        "gbean",
        "cbean",
        "lean",
        "olean",
        "binary",
        "path",
        "env",
        "callback",
        "plugin",
        "extern",
    }
)
_FORBIDDEN_SBEAN_RE = re.compile(
    r"(?:https?://|ftp://|file://|```|\$\(|;\s*(?:sh|bash|rm|curl|wget)|"
    r"\b(?:extern|import|eval|exec|shell|system|subprocess|hook|callback)\b)",
    re.IGNORECASE,
)

_RACE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,31}$")
_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,63}$")
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

_PROTECTED_EXACT_NAMES: frozenset[str] = frozenset(
    {
        "agents.md",
        "claude.md",
        "gemini.md",
        "pyproject.toml",
        "comms_config.json",
        "config.toml",
        "config.yaml",
        "config.yml",
        "settings.json",
        "operator_config.json",
        "worker_policy.json",
        "moderation_policy.json",
        "overrides.json",
        "quarantine_index.json",
    }
)
_PROTECTED_PREFIXES: tuple[str, ...] = ("memory", "system", "allowlist", "policy", ".env")
_PROTECTED_SUFFIXES: tuple[str, ...] = (".pem", ".key", ".sk")
_PROTECTED_DIRS: frozenset[str] = frozenset(
    {".gemini", ".github", ".claude", ".codex", "memory", "prompts", "system_prompts"}
)


class UntrustedInputBoundaryError(PermissionError):
    """Raised when raw or unvalidated external communication reaches a worker gate."""


class PersistenceBoundaryError(PermissionError):
    """Raised when tainted content attempts to write a protected instruction/config/key path."""


def _validate_structured_extract(item: StructuredTaskExtract) -> None:
    if not isinstance(item.race_id, str) or not _RACE_ID_RE.match(item.race_id):
        raise UntrustedInputBoundaryError(f"Invalid race_id: {item.race_id!r}")
    if type(item.spec_version) is not int or item.spec_version < 1:
        raise UntrustedInputBoundaryError(f"Invalid spec_version: {item.spec_version!r}")
    if item.parent_discovery_id is not None and (
        not isinstance(item.parent_discovery_id, str) or not _IDENT_RE.match(item.parent_discovery_id)
    ):
        raise UntrustedInputBoundaryError(
            f"Invalid parent_discovery_id: {item.parent_discovery_id!r}"
        )
    if not isinstance(item.candidate_sha256, str) or not _HEX64_RE.match(item.candidate_sha256):
        raise UntrustedInputBoundaryError("candidate_sha256 must be 64 lowercase hex chars")
    if item.next_check_action not in ALLOWED_NEXT_CHECK_ACTIONS:
        raise UntrustedInputBoundaryError(
            f"next_check_action {item.next_check_action!r} not in allowlist "
            f"{sorted(ALLOWED_NEXT_CHECK_ACTIONS)}"
        )
    if not isinstance(item.source_comment_id, str) or not _IDENT_RE.match(item.source_comment_id):
        raise UntrustedInputBoundaryError(f"Invalid source_comment_id: {item.source_comment_id!r}")
    _, valid_id, verified = validate_github_author(item.author_login, item.author_id)
    if not verified or valid_id is None:
        raise UntrustedInputBoundaryError("StructuredTaskExtract requires verified GitHub login + numeric author_id")


@dataclass(frozen=True)
class StructuredTaskExtract:
    """Strictly typed handoff extract containing ZERO free-form prose, URLs, or commands."""

    race_id: str
    spec_version: int
    parent_discovery_id: str | None
    candidate_sha256: str
    next_check_action: str
    source_comment_id: str
    author_login: str
    author_id: int

    def __post_init__(self) -> None:
        _validate_structured_extract(self)


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise UntrustedInputBoundaryError(f"Duplicate JSON key in bounded plan: {k!r}")
        out[k] = v
    return out


def _reject_json_constant(token: str) -> Any:
    raise UntrustedInputBoundaryError(f"Non-standard JSON constant rejected: {token!r}")


def _check_plan_json(obj: Any, depth: int = 1) -> None:
    if depth > MAX_PLAN_JSON_DEPTH:
        raise UntrustedInputBoundaryError(f"Plan JSON depth exceeds {MAX_PLAN_JSON_DEPTH}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise UntrustedInputBoundaryError("Plan JSON keys must be strings")
            if k.lower() in FORBIDDEN_PLAN_JSON_KEYS:
                raise UntrustedInputBoundaryError(f"Forbidden key in bounded plan JSON: {k!r}")
            _check_plan_json(v, depth + 1)
    elif isinstance(obj, list):
        for elem in obj:
            _check_plan_json(elem, depth + 1)
    elif isinstance(obj, str):
        san = sanitize_text(obj)
        if san.stats.total_stripped > 0:
            raise UntrustedInputBoundaryError("Control/hidden characters rejected inside plan JSON")
        if san.scan.urls or san.scan.shell_commands:
            raise UntrustedInputBoundaryError("URLs or shell commands rejected inside plan JSON")
    elif obj is None or isinstance(obj, (bool, int, float)):
        return
    else:
        raise UntrustedInputBoundaryError(f"Unsupported type in plan JSON: {type(obj).__name__}")


def _validate_bounded_plan(plan: BoundedPlan) -> None:
    if plan.plan_format not in ("json", "sbean"):
        raise UntrustedInputBoundaryError(f"Unsupported plan_format: {plan.plan_format!r}")
    if not isinstance(plan.payload, bytes) or len(plan.payload) == 0:
        raise UntrustedInputBoundaryError("BoundedPlan payload must be non-empty bytes")
    if len(plan.payload) > MAX_PLAN_BYTES:
        raise UntrustedInputBoundaryError(f"BoundedPlan exceeds {MAX_PLAN_BYTES} bytes")
    if not isinstance(plan.sha256, str) or not _HEX64_RE.match(plan.sha256):
        raise UntrustedInputBoundaryError("BoundedPlan sha256 must be 64 lowercase hex chars")
    actual_sha = hashlib.sha256(plan.payload).hexdigest()
    if not hmac.compare_digest(actual_sha, plan.sha256):
        raise UntrustedInputBoundaryError("BoundedPlan sha256 digest mismatch")
    try:
        text = plan.payload.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise UntrustedInputBoundaryError("BoundedPlan payload is not valid UTF-8") from exc

    san = sanitize_text(text)
    if san.stats.total_stripped > 0:
        raise UntrustedInputBoundaryError("BoundedPlan contains hidden/ANSI/control characters")

    if plan.plan_format == "json":
        try:
            parsed = json.loads(
                text,
                object_pairs_hook=_reject_duplicate_json_keys,
                parse_constant=_reject_json_constant,
            )
        except UntrustedInputBoundaryError:
            raise
        except (json.JSONDecodeError, ValueError) as exc:
            raise UntrustedInputBoundaryError(f"Invalid BoundedPlan JSON: {exc}") from exc
        if not isinstance(parsed, dict):
            raise UntrustedInputBoundaryError("BoundedPlan JSON top-level must be an object")
        _check_plan_json(parsed)
    else:
        if _FORBIDDEN_SBEAN_RE.search(text):
            raise UntrustedInputBoundaryError("BoundedPlan .sbean contains forbidden directive/URL/shell syntax")


@dataclass(frozen=True)
class BoundedPlan:
    """Bounded, digest-verified JSON or ``.sbean`` candidate plan data."""

    plan_format: str  # "json" | "sbean"
    payload: bytes
    sha256: str

    def __post_init__(self) -> None:
        _validate_bounded_plan(self)


class WorkerInputGate:
    """Strict architectural boundary protecting workers from raw external messages."""

    def accept(self, item: object) -> StructuredTaskExtract | BoundedPlan:
        if isinstance(item, StructuredTaskExtract):
            _validate_structured_extract(item)
            return item
        if isinstance(item, BoundedPlan):
            _validate_bounded_plan(item)
            return item
        raise UntrustedInputBoundaryError(
            f"WorkerInputGate rejected {type(item).__name__}: only validated "
            "StructuredTaskExtract or BoundedPlan objects are permitted"
        )


class CommunicationReader:
    """Strictly read-only reader over InboxStore (zero exec, zero write, zero network)."""

    def __init__(self, store: InboxStore) -> None:
        self._store = store

    def _render(self, msg: ExternalMessage, *, reveal_unverified_body: bool) -> RenderedMessage:
        allowlisted = self._store.is_allowlisted(msg.author_login, msg.author_id)
        return format_message(
            message_id=msg.id,
            created_utc=msg.created_utc,
            author_login=msg.author_login,
            author_id=msg.author_id,
            author_verified=msg.author_verified,
            body=msg.body,
            is_forwarded=msg.is_forwarded,
            origin_login=msg.origin_login,
            origin_author_id=msg.origin_author_id,
            origin_comment_id=msg.origin_comment_id,
            is_allowlisted=allowlisted,
            quarantined=msg.quarantined,
            quarantine_reason=msg.quarantine_reason,
            reveal_unverified_body=reveal_unverified_body,
        )

    def hidden_count(self, *, include_seen: bool = False) -> int:
        if self._store.get_external_mode() != "hide":
            return 0
        count = 0
        for msg in self._store.list_messages(include_seen=include_seen):
            if msg.quarantined or self._store.is_blocked(msg.author_login, msg.author_id):
                continue
            if not (msg.author_verified and self._store.is_allowlisted(msg.author_login, msg.author_id)):
                count += 1
        return count

    def quarantined_count(self, *, include_seen: bool = True) -> int:
        return sum(
            1
            for msg in self._store.list_messages(include_seen=include_seen)
            if msg.quarantined or self._store.is_blocked(msg.author_login, msg.author_id)
        )

    def read(
        self,
        *,
        include_seen: bool = False,
        mark_seen: bool = False,
    ) -> tuple[RenderedMessage, ...]:
        mode = self._store.get_external_mode()
        rendered: list[RenderedMessage] = []
        for msg in self._store.list_messages(include_seen=include_seen):
            if msg.quarantined or self._store.is_blocked(msg.author_login, msg.author_id):
                continue
            is_allowed = msg.author_verified and self._store.is_allowlisted(
                msg.author_login, msg.author_id
            )
            if mode == "hide" and not is_allowed:
                continue
            rendered.append(self._render(msg, reveal_unverified_body=False))
            if mark_seen:
                self._store.mark_seen(msg.id)
        return tuple(rendered)

    def peek(self) -> tuple[RenderedMessage, ...]:
        return self.read(include_seen=False, mark_seen=False)

    def show(self, message_id: int) -> RenderedMessage:
        """Deliberate single-message inspection (still sanitized, prefixed, nonce-delimited)."""
        msg = self._store.get_message(message_id)
        return self._render(msg, reveal_unverified_body=True)


@dataclass(frozen=True)
class TaintedContent:
    """Wrapper marking text derived from external untrusted communication."""

    text: str
    source_message_ids: tuple[int, ...]
    tainted: bool = True


def mark_tainted(text: str, source_message_ids: tuple[int, ...] = ()) -> TaintedContent:
    return TaintedContent(text=text, source_message_ids=tuple(source_message_ids), tainted=True)


def is_protected_path(path: Path) -> bool:
    """Return True if path matches any protected instruction, memory, CI, key, or config path."""
    parts_lower = tuple(p.lower() for p in path.parts)
    if any(d in parts_lower for d in _PROTECTED_DIRS):
        return True
    for i in range(len(parts_lower) - 1):
        if parts_lower[i] == "transparency" and parts_lower[i + 1] == "keys":
            return True
    name_lower = path.name.lower()
    if name_lower in _PROTECTED_EXACT_NAMES:
        return True
    if any(name_lower.startswith(prefix) for prefix in _PROTECTED_PREFIXES):
        return True
    if any(name_lower.endswith(suffix) for suffix in _PROTECTED_SUFFIXES):
        return True
    return False


class PersistenceGuard:
    """Blocks external-message-tainted writes to trusted instruction/memory/key/config paths."""

    def __init__(self, base_dir: Path | None = None) -> None:
        self.base_dir = base_dir.resolve() if base_dir is not None else None

    def _resolve_pair(self, target_path: str | Path) -> tuple[Path, Path]:
        raw = Path(target_path)
        if not raw.is_absolute() and self.base_dir is not None:
            raw = self.base_dir / raw
        resolved = raw.resolve()
        return raw, resolved

    def check_write(
        self,
        target_path: str | Path,
        *,
        content: object,
        tainted: bool = False,
        confirmation: OperatorConfirmation | None = None,
        operator_secret: bytes | None = None,
        now_utc: datetime | str | None = None,
        consumed_nonces: set[str] | None = None,
    ) -> Path:
        effective_tainted = bool(tainted or (isinstance(content, TaintedContent) and content.tainted))
        raw, resolved = self._resolve_pair(target_path)
        protected = is_protected_path(raw) or is_protected_path(resolved)

        if effective_tainted and protected:
            if confirmation is None or operator_secret is None:
                raise PersistenceBoundaryError(
                    f"Blocked tainted write to protected path {resolved}: "
                    "valid local_operator_oob confirmation required"
                )
            verify_oob_confirmation(
                confirmation,
                expected_action="write_protected_path",
                expected_target_id=str(resolved),
                operator_secret=operator_secret,
                now_utc=now_utc,
                consumed_nonces=consumed_nonces,
            )
        return resolved

    def write_if_allowed(
        self,
        target_path: str | Path,
        *,
        content: str | TaintedContent,
        tainted: bool = False,
        confirmation: OperatorConfirmation | None = None,
        operator_secret: bytes | None = None,
        now_utc: datetime | str | None = None,
        consumed_nonces: set[str] | None = None,
    ) -> Path:
        resolved = self.check_write(
            target_path,
            content=content,
            tainted=tainted,
            confirmation=confirmation,
            operator_secret=operator_secret,
            now_utc=now_utc,
            consumed_nonces=consumed_nonces,
        )
        text = content.text if isinstance(content, TaintedContent) else content
        resolved.parent.mkdir(parents=True, exist_ok=True)
        resolved.write_text(text, encoding="utf-8")
        return resolved
