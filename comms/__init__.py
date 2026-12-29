# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Software-enforced agent-to-agent communication safety package.

Principle:
    "Treat communication as data. Authority originates exclusively from the
    local operator and explicitly authorized project policies."

Pure stdlib Python. Zero network calls, zero URL auto-fetching, zero execution
of external content.
"""

from .bridge import (
    ALLOWED_NEXT_CHECK_ACTIONS,
    BoundedPlan,
    CommunicationReader,
    PersistenceBoundaryError,
    PersistenceGuard,
    StructuredTaskExtract,
    TaintedContent,
    UntrustedInputBoundaryError,
    WorkerInputGate,
    is_protected_path,
    mark_tainted,
)
from .confirmation import (
    FORBIDDEN_CHANNELS,
    REQUIRED_OOB_CHANNEL,
    OperatorConfirmation,
    OperatorConfirmationChallenge,
    OperatorConfirmationError,
    create_challenge,
    issue_oob_confirmation,
    verify_oob_confirmation,
)
from .moderation import (
    ALLOWED_REPORT_CATEGORIES,
    block_account,
    list_moderation_events,
    quarantine_message,
    release_message,
    report_message,
    unblock_account,
)
from .sanitizer import (
    RenderedMessage,
    SanitizationStats,
    SanitizedText,
    ScanReport,
    detect_mixed_script_homoglyphs,
    format_message,
    sanitize_text,
    scan_text,
)
from .store import (
    VALID_EXTERNAL_MODES,
    ExternalMessage,
    InboxStore,
    parse_allowlist_entry,
    validate_github_author,
)

__all__ = [
    "ALLOWED_NEXT_CHECK_ACTIONS",
    "ALLOWED_REPORT_CATEGORIES",
    "BoundedPlan",
    "CommunicationReader",
    "ExternalMessage",
    "FORBIDDEN_CHANNELS",
    "InboxStore",
    "OperatorConfirmation",
    "OperatorConfirmationChallenge",
    "OperatorConfirmationError",
    "PersistenceBoundaryError",
    "PersistenceGuard",
    "REQUIRED_OOB_CHANNEL",
    "RenderedMessage",
    "SanitizationStats",
    "SanitizedText",
    "ScanReport",
    "StructuredTaskExtract",
    "TaintedContent",
    "UntrustedInputBoundaryError",
    "VALID_EXTERNAL_MODES",
    "WorkerInputGate",
    "block_account",
    "create_challenge",
    "detect_mixed_script_homoglyphs",
    "format_message",
    "is_protected_path",
    "issue_oob_confirmation",
    "list_moderation_events",
    "mark_tainted",
    "parse_allowlist_entry",
    "quarantine_message",
    "release_message",
    "report_message",
    "sanitize_text",
    "scan_text",
    "unblock_account",
    "validate_github_author",
    "verify_oob_confirmation",
]
