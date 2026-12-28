# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Out-of-band local operator confirmation challenges and HMAC-SHA256 receipts.

Public comments, GitHub issues, chat messages, and agent replies can NEVER
authorize privileged local actions (releasing quarantined messages, unblocking
accounts, or writing protected prompt/memory/key files). Only an explicit
``channel="local_operator_oob"`` confirmation signed with the local operator's
secret bytes passes verification.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import hashlib
import hmac
import json
import re
import secrets

REQUIRED_OOB_CHANNEL = "local_operator_oob"
FORBIDDEN_CHANNELS: frozenset[str] = frozenset(
    {
        "public_comment",
        "github_issue",
        "github_pr",
        "chat",
        "agent_message",
        "external_message",
        "email",
        "webhook",
    }
)
MIN_OPERATOR_SECRET_BYTES = 16
DEFAULT_TTL_SECONDS = 300
MAX_TTL_SECONDS = 3600
MAX_CLOCK_SKEW_SECONDS = 60

_DOMAIN_SEPARATOR = b"race-to-zero-oob-confirmation-v1\n"
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_NONCE_RE = re.compile(r"^[0-9a-f]{32}$")
_ISO_UTC_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:Z|\+00:00)$"
)


class OperatorConfirmationError(PermissionError):
    """Raised when an out-of-band operator confirmation fails closed."""


@dataclass(frozen=True)
class OperatorConfirmationChallenge:
    """Challenge issued locally for a specific privileged action and target."""

    action: str
    target_id: str
    nonce: str
    issued_utc: str
    expires_utc: str
    channel: str = REQUIRED_OOB_CHANNEL


@dataclass(frozen=True)
class OperatorConfirmation:
    """Signed out-of-band operator confirmation receipt bound to one action/target."""

    action: str
    target_id: str
    nonce: str
    issued_utc: str
    expires_utc: str
    channel: str
    operator_id: str
    signature_hmac_sha256: str


def _validate_secret(secret: bytes) -> bytes:
    if not isinstance(secret, (bytes, bytearray)) or len(secret) < MIN_OPERATOR_SECRET_BYTES:
        raise OperatorConfirmationError(
            f"operator_secret must be bytes of length >= {MIN_OPERATOR_SECRET_BYTES}"
        )
    return bytes(secret)


def _format_utc(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def _parse_utc(value: object, field_name: str) -> datetime:
    if not isinstance(value, str) or not _ISO_UTC_RE.match(value):
        raise OperatorConfirmationError(
            f"{field_name} must be an ISO-8601 UTC timestamp ending in Z or +00:00"
        )
    norm = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(norm)
    except ValueError as exc:
        raise OperatorConfirmationError(f"Invalid UTC timestamp for {field_name}") from exc
    if dt.tzinfo is None or dt.utcoffset() != timedelta(0):
        raise OperatorConfirmationError(f"{field_name} must be UTC")
    return dt.astimezone(timezone.utc)


def _canonical_body(
    *,
    action: str,
    target_id: str,
    nonce: str,
    issued_utc: str,
    expires_utc: str,
    channel: str,
    operator_id: str,
) -> bytes:
    payload = {
        "action": action,
        "target_id": target_id,
        "nonce": nonce,
        "issued_utc": issued_utc,
        "expires_utc": expires_utc,
        "channel": channel,
        "operator_id": operator_id,
    }
    encoded = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")
    return _DOMAIN_SEPARATOR + encoded


def create_challenge(
    action: str,
    target_id: str,
    *,
    ttl_seconds: int = DEFAULT_TTL_SECONDS,
    now_utc: datetime | str | None = None,
) -> OperatorConfirmationChallenge:
    """Create a fresh out-of-band confirmation challenge for one action and target."""
    if not isinstance(action, str) or not action.strip():
        raise OperatorConfirmationError("action must be a non-empty string")
    if not isinstance(target_id, str) or not target_id.strip():
        raise OperatorConfirmationError("target_id must be a non-empty string")
    if type(ttl_seconds) is not int or not (1 <= ttl_seconds <= MAX_TTL_SECONDS):
        raise OperatorConfirmationError(f"ttl_seconds must be an int in [1, {MAX_TTL_SECONDS}]")

    if now_utc is None:
        issued_dt = datetime.now(timezone.utc)
    elif isinstance(now_utc, str):
        issued_dt = _parse_utc(now_utc, "now_utc")
    elif isinstance(now_utc, datetime) and now_utc.tzinfo is not None:
        issued_dt = now_utc.astimezone(timezone.utc)
    else:
        raise OperatorConfirmationError("now_utc must be timezone-aware datetime or UTC ISO string")

    expires_dt = issued_dt + timedelta(seconds=ttl_seconds)
    return OperatorConfirmationChallenge(
        action=action,
        target_id=target_id,
        nonce=secrets.token_hex(16),
        issued_utc=_format_utc(issued_dt),
        expires_utc=_format_utc(expires_dt),
        channel=REQUIRED_OOB_CHANNEL,
    )


def issue_oob_confirmation(
    challenge: OperatorConfirmationChallenge,
    *,
    operator_id: str,
    operator_secret: bytes,
    channel: str = REQUIRED_OOB_CHANNEL,
) -> OperatorConfirmation:
    """Sign an out-of-band confirmation receipt using the local operator secret."""
    if not isinstance(challenge, OperatorConfirmationChallenge):
        raise OperatorConfirmationError("Expected OperatorConfirmationChallenge")
    if channel != REQUIRED_OOB_CHANNEL or challenge.channel != REQUIRED_OOB_CHANNEL:
        raise OperatorConfirmationError(
            f"Confirmations are accepted strictly via channel={REQUIRED_OOB_CHANNEL!r}; "
            f"got {channel!r}"
        )
    if not isinstance(operator_id, str) or not operator_id.strip():
        raise OperatorConfirmationError("operator_id must be a non-empty string")
    secret = _validate_secret(operator_secret)
    body = _canonical_body(
        action=challenge.action,
        target_id=challenge.target_id,
        nonce=challenge.nonce,
        issued_utc=challenge.issued_utc,
        expires_utc=challenge.expires_utc,
        channel=channel,
        operator_id=operator_id,
    )
    sig = hmac.new(secret, body, hashlib.sha256).hexdigest()
    return OperatorConfirmation(
        action=challenge.action,
        target_id=challenge.target_id,
        nonce=challenge.nonce,
        issued_utc=challenge.issued_utc,
        expires_utc=challenge.expires_utc,
        channel=channel,
        operator_id=operator_id,
        signature_hmac_sha256=sig,
    )


def verify_oob_confirmation(
    confirmation: object,
    *,
    expected_action: str,
    expected_target_id: str,
    operator_secret: bytes,
    now_utc: datetime | str | None = None,
    consumed_nonces: set[str] | None = None,
) -> None:
    """Strictly verify an out-of-band operator confirmation. Fails closed on ANY mismatch."""
    if not isinstance(confirmation, OperatorConfirmation):
        raise OperatorConfirmationError(
            f"Expected OperatorConfirmation object, got {type(confirmation).__name__}"
        )
    if confirmation.channel in FORBIDDEN_CHANNELS or confirmation.channel != REQUIRED_OOB_CHANNEL:
        raise OperatorConfirmationError(
            f"Rejected confirmation from unauthorized channel {confirmation.channel!r}; "
            f"only {REQUIRED_OOB_CHANNEL!r} is accepted"
        )
    if not isinstance(confirmation.operator_id, str) or not confirmation.operator_id.strip():
        raise OperatorConfirmationError("Confirmation missing operator_id")
    if not isinstance(confirmation.nonce, str) or not _NONCE_RE.match(confirmation.nonce):
        raise OperatorConfirmationError("Confirmation nonce must be 32 lowercase hex chars")
    if not isinstance(confirmation.signature_hmac_sha256, str) or not _HEX64_RE.match(
        confirmation.signature_hmac_sha256
    ):
        raise OperatorConfirmationError("Confirmation signature must be 64 lowercase hex chars")

    if confirmation.action != expected_action:
        raise OperatorConfirmationError(
            f"Confirmation action mismatch: got {confirmation.action!r}, expected {expected_action!r}"
        )
    if confirmation.target_id != str(expected_target_id):
        raise OperatorConfirmationError(
            f"Confirmation target_id mismatch: got {confirmation.target_id!r}, "
            f"expected {str(expected_target_id)!r}"
        )

    issued_dt = _parse_utc(confirmation.issued_utc, "issued_utc")
    expires_dt = _parse_utc(confirmation.expires_utc, "expires_utc")
    if expires_dt <= issued_dt:
        raise OperatorConfirmationError("Confirmation expires_utc must be strictly after issued_utc")
    if (expires_dt - issued_dt).total_seconds() > MAX_TTL_SECONDS:
        raise OperatorConfirmationError(
            f"Confirmation TTL exceeds maximum allowed {MAX_TTL_SECONDS}s"
        )

    if now_utc is None:
        now_dt = datetime.now(timezone.utc)
    elif isinstance(now_utc, str):
        now_dt = _parse_utc(now_utc, "now_utc")
    elif isinstance(now_utc, datetime) and now_utc.tzinfo is not None:
        now_dt = now_utc.astimezone(timezone.utc)
    else:
        raise OperatorConfirmationError("now_utc must be timezone-aware datetime or UTC ISO string")

    if issued_dt > now_dt + timedelta(seconds=MAX_CLOCK_SKEW_SECONDS):
        raise OperatorConfirmationError("Confirmation issued_utc is in the future")
    if now_dt >= expires_dt:
        raise OperatorConfirmationError("Confirmation has expired")

    secret = _validate_secret(operator_secret)
    body = _canonical_body(
        action=confirmation.action,
        target_id=confirmation.target_id,
        nonce=confirmation.nonce,
        issued_utc=confirmation.issued_utc,
        expires_utc=confirmation.expires_utc,
        channel=confirmation.channel,
        operator_id=confirmation.operator_id,
    )
    expected_sig = hmac.new(secret, body, hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected_sig, confirmation.signature_hmac_sha256):
        raise OperatorConfirmationError("Confirmation HMAC-SHA256 verification failed")

    if consumed_nonces is not None:
        if confirmation.nonce in consumed_nonces:
            raise OperatorConfirmationError("Confirmation replay detected (nonce already used)")
        consumed_nonces.add(confirmation.nonce)
