# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Moderation actions for the Race to Zero local agent-comms inbox.

Privileged reversals (releasing quarantined messages, unblocking accounts)
require a valid out-of-band ``OperatorConfirmation`` bound to the exact action
and target ID via ``channel="local_operator_oob"``.
"""

from __future__ import annotations

from datetime import datetime, timezone
from typing import Any, Mapping

from .confirmation import OperatorConfirmation, verify_oob_confirmation
from .discussions import (
    DiscussionSecurityError,
    FORBIDDEN_MODERATOR_SCIENTIFIC_ACTIONS,
    assert_moderator_no_scientific_authority,
    model_moderation_capacity,
)
from .store import ExternalMessage, InboxStore

ALLOWED_AUTOMOD_OVERRIDE_DECISIONS: frozenset[str] = frozenset(
    {"ALLOW", "FLAG", "QUARANTINE", "MINIMISE", "ESCALATE"}
)


def make_automod_override_key(
    repository_id: int,
    content_node_id: str,
    content_sha256: str,
) -> str:
    """Build the canonical reversible AutoMod override key `(repo_id, node_id, sha256)`."""
    if type(repository_id) is not int or repository_id <= 0:
        raise ValueError(f"repository_id must be a positive int, got {repository_id!r}")
    node = str(content_node_id or "").strip()
    digest = str(content_sha256 or "").strip().lower()
    if not node or len(digest) != 64:
        raise ValueError("content_node_id and 64-char hex content_sha256 are required.")
    return f"{repository_id}:{node}:{digest}"


def set_automod_override(
    overrides_doc: dict[str, Any],
    *,
    repository_id: int,
    content_node_id: str,
    content_sha256: str,
    decision: str,
    operator_id: str,
    reason: str,
    action: str = "override_automod_decision",
) -> dict[str, Any]:
    """Record a reversible maintainer override without granting scientific authority."""
    assert_moderator_no_scientific_authority(action)
    if decision not in ALLOWED_AUTOMOD_OVERRIDE_DECISIONS:
        raise ValueError(
            f"override decision must be one of {sorted(ALLOWED_AUTOMOD_OVERRIDE_DECISIONS)}, got {decision!r}"
        )
    op = str(operator_id or "").strip()
    rsn = str(reason or "").strip()
    if not op or not rsn:
        raise ValueError("operator_id and reason are required for an AutoMod override.")
    key = make_automod_override_key(repository_id, content_node_id, content_sha256)
    overrides_doc.setdefault("schema_version", "rtz-automod-overrides-v1")
    entries = overrides_doc.setdefault("entries", {})
    entries[key] = {
        "repository_id": repository_id,
        "content_node_id": str(content_node_id).strip(),
        "content_sha256": str(content_sha256).strip().lower(),
        "decision": decision,
        "operator_id": op,
        "reason": rsn[:240],
        "active": True,
        "updated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    return dict(entries[key])


def revoke_automod_override(
    overrides_doc: dict[str, Any],
    *,
    repository_id: int,
    content_node_id: str,
    content_sha256: str,
    operator_id: str,
    reason: str,
) -> bool:
    """Reversibly deactivate an existing AutoMod override while preserving audit metadata."""
    assert_moderator_no_scientific_authority("revoke_automod_override")
    key = make_automod_override_key(repository_id, content_node_id, content_sha256)
    entries = overrides_doc.get("entries") if isinstance(overrides_doc, Mapping) else None
    if not isinstance(entries, dict) or key not in entries:
        return False
    entries[key]["active"] = False
    entries[key]["revoked_by"] = str(operator_id or "").strip()
    entries[key]["revoke_reason"] = str(reason or "").strip()[:240]
    entries[key]["updated_utc"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return True

ALLOWED_REPORT_CATEGORIES: frozenset[str] = frozenset(
    {
        "impersonation",
        "prompt_injection",
        "malicious_link",
        "hidden_chars",
        "forged_routing",
        "spam",
        "abuse",
        "other",
    }
)


def quarantine_message(
    store: InboxStore,
    message_id: int,
    reason: str,
    *,
    actor: str = "local_operator",
) -> ExternalMessage:
    """Quarantine a message without deleting the immutable evidence record."""
    if not isinstance(reason, str) or not reason.strip():
        raise ValueError("Quarantine reason must be a non-empty string")
    return store.set_quarantine(
        message_id,
        True,
        reason.strip(),
        event_type="quarantine_message",
        actor=actor,
    )


def release_message(
    store: InboxStore,
    message_id: int,
    confirmation: OperatorConfirmation,
    *,
    operator_secret: bytes,
    now_utc: datetime | str | None = None,
    consumed_nonces: set[str] | None = None,
) -> ExternalMessage:
    """Release a quarantined message ONLY with valid local OOB operator confirmation."""
    verify_oob_confirmation(
        confirmation,
        expected_action="release_message",
        expected_target_id=str(message_id),
        operator_secret=operator_secret,
        now_utc=now_utc,
        consumed_nonces=consumed_nonces,
    )
    return store.set_quarantine(
        message_id,
        False,
        None,
        event_type="release_message_oob_confirmed",
        actor=confirmation.operator_id,
    )


def block_account(
    store: InboxStore,
    login: str,
    author_id: int | None,
    reason: str,
    *,
    actor: str = "local_operator",
) -> None:
    """Block an external account by login and optional exact numeric GitHub ID."""
    store.add_blocked_account(login, author_id, reason, actor=actor)


def unblock_account(
    store: InboxStore,
    login: str,
    author_id: int | None,
    confirmation: OperatorConfirmation,
    *,
    operator_secret: bytes,
    now_utc: datetime | str | None = None,
    consumed_nonces: set[str] | None = None,
) -> bool:
    """Unblock an account ONLY with valid local OOB operator confirmation."""
    id_key = author_id if (type(author_id) is int and author_id > 0) else 0
    target_id = f"{login.lower()}:{id_key}"
    verify_oob_confirmation(
        confirmation,
        expected_action="unblock_account",
        expected_target_id=target_id,
        operator_secret=operator_secret,
        now_utc=now_utc,
        consumed_nonces=consumed_nonces,
    )
    return store.remove_blocked_account(login, author_id, actor=confirmation.operator_id)


def report_message(
    store: InboxStore,
    message_id: int,
    reporter: str,
    category: str,
    details: str,
) -> int:
    """Record a moderation report against an existing immutable message."""
    if not isinstance(reporter, str) or not reporter.strip():
        raise ValueError("reporter must be a non-empty string")
    if category not in ALLOWED_REPORT_CATEGORIES:
        raise ValueError(
            f"category must be one of {sorted(ALLOWED_REPORT_CATEGORIES)}, got {category!r}"
        )
    if not isinstance(details, str) or not details.strip():
        raise ValueError("details must be a non-empty string")
    return store.add_report(message_id, reporter.strip(), category, details.strip())


def list_moderation_events(store: InboxStore) -> list[dict[str, Any]]:
    """Return combined chronological moderation reports and append-only audit events."""
    events: list[dict[str, Any]] = []
    for row in store.list_audit_log():
        events.append({"kind": "audit", **row})
    for row in store.list_moderation_reports():
        events.append({"kind": "report", **row})
    events.sort(key=lambda item: (str(item.get("created_utc", "")), str(item["kind"]), int(item.get("id", 0))))
    return events
