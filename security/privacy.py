# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Data minimisation, redaction, and pre-publication privacy leak checks."""

from __future__ import annotations

import re
from typing import Any, Mapping

REDACTED_MARKER = "[REDACTED]"

_SENSITIVE_KEY_NAMES: frozenset[str] = frozenset({
    "password",
    "passwd",
    "secret",
    "client_secret",
    "api_key",
    "apikey",
    "access_token",
    "auth_token",
    "bearer_token",
    "private_key",
    "private_key_pem",
    "signing_key",
    "cookie",
    "authorization",
    "serial",
    "serial_number",
    "hw_serial",
    "board_serial",
    "device_serial",
    "uuid_hw",
    "gpu_uuid",
    "chassis_serial",
    "mac_address",
    "private_benchmark_input",
    "private_inputs",
    "confirmation_secret_data",
    "raw_transcript",
    "chat_history",
    "agent_transcript",
    "prompt_history",
})

_PEM_PRIV_RE = re.compile(
    r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----[\s\S]*?-----END [A-Z0-9 ]*PRIVATE KEY-----"
)
_TOKEN_RE = re.compile(
    r"\b(?:gh[pousr]_[A-Za-z0-9_]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9]{16,}|"
    r"AKIA[0-9A-Z]{16}|xox[baprs]-[A-Za-z0-9-]{10,})\b"
)
_BEARER_RE = re.compile(r"\bBearer\s+[A-Za-z0-9._\-]{16,}", re.IGNORECASE)
_PRIVATE_PATH_RE = re.compile(
    r"(?:/home/[A-Za-z0-9._-]+(?:/[^\s\"',;]*)?|"
    r"/Users/[A-Za-z0-9._-]+(?:/[^\s\"',;]*)?|"
    r"[A-Za-z]:\\Users\\[A-Za-z0-9._-]+(?:\\[^\s\"',;]*)?)"
)
_IPV4_RE = re.compile(
    r"\b(?:(?:25[0-5]|2[0-4]\d|1?\d?\d)\.){3}(?:25[0-5]|2[0-4]\d|1?\d?\d)\b"
)
_IPV6_RE = re.compile(
    r"(?<![0-9A-Fa-f:])(?:[0-9A-Fa-f]{1,4}:){2,7}[0-9A-Fa-f]{1,4}(?![0-9A-Fa-f:])"
    r"|(?<![0-9A-Fa-f:])(?:[0-9A-Fa-f]{1,4}:){1,6}:[0-9A-Fa-f]{1,4}(?![0-9A-Fa-f:])"
)

_STRING_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("private_key_pem", _PEM_PRIV_RE),
    ("credential_token", _TOKEN_RE),
    ("bearer_token", _BEARER_RE),
    ("private_fs_path", _PRIVATE_PATH_RE),
    ("ipv4_address", _IPV4_RE),
    ("ipv6_address", _IPV6_RE),
)


class PrivacyError(ValueError):
    """Raised when `assert_privacy_clean` detects sensitive or non-public data."""


def _is_sensitive_key(key: str) -> bool:
    return key.strip().lower() in _SENSITIVE_KEY_NAMES


def _redact_string(value: str) -> str:
    out = value
    for _, pattern in _STRING_RULES:
        out = pattern.sub(REDACTED_MARKER, out)
    return out


def sanitize_for_publication(obj: Any) -> Any:
    """Return a deep-copied object with secrets, paths, IPs, serials & transcripts removed.

    Legitimate public fields (`sha256`, `race_id`, `github_login`, `device_class`,
    numeric latencies, etc.) are preserved untouched.
    """
    if isinstance(obj, Mapping):
        clean: dict[str, Any] = {}
        for k, v in obj.items():
            key_str = str(k)
            if _is_sensitive_key(key_str):
                continue
            clean[key_str] = sanitize_for_publication(v)
        return clean
    if isinstance(obj, list):
        return [sanitize_for_publication(item) for item in obj]
    if isinstance(obj, tuple):
        return [sanitize_for_publication(item) for item in obj]
    if isinstance(obj, str):
        return _redact_string(obj)
    return obj


def find_privacy_violations(obj: Any, path: str = "$") -> list[dict[str, str]]:
    """Scan an object recursively and report all privacy/secret leakage findings."""
    findings: list[dict[str, str]] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            key_str = str(k)
            child_path = f"{path}.{key_str}"
            if _is_sensitive_key(key_str):
                findings.append({"path": child_path, "kind": f"forbidden_field:{key_str.lower()}"})
                continue
            findings.extend(find_privacy_violations(v, child_path))
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            findings.extend(find_privacy_violations(item, f"{path}[{idx}]"))
    elif isinstance(obj, str):
        for kind, pattern in _STRING_RULES:
            if pattern.search(obj):
                findings.append({"path": path, "kind": kind})
    return findings


def assert_privacy_clean(obj: Any) -> None:
    """Raise `PrivacyError` if `obj` contains any sensitive or non-public data."""
    findings = find_privacy_violations(obj)
    if findings:
        summary = ", ".join(f"{f['kind']}@{f['path']}" for f in findings[:10])
        if len(findings) > 10:
            summary += f" (+{len(findings) - 10} more)"
        raise PrivacyError(f"Publication privacy check failed: {summary}")
