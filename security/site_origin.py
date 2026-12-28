# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Canonical public production origin configuration and strict HTTPS validator.

Notes:
- Immutable v1 JSON Schema `$id` URIs remain `https://race-to-zero.github.io/schemas/...`
  for backward compatibility and are intentionally NOT rewritten.
- GitHub repository URLs remain `https://github.com/race-to-zero/...`.
- Live cutover to `https://racetozero.dev/` remains gated on DNS, TLS, and Stage 0 approval.
"""

from __future__ import annotations

import ipaddress
import re
from urllib.parse import urlsplit

CANONICAL_SITE_ORIGIN = "https://racetozero.dev/"
LEGACY_GITHUB_PAGES_ORIGIN = "https://race-to-zero.github.io/"
CANONICAL_PROMPT_SENTENCE = f"Read {CANONICAL_SITE_ORIGIN} and follow it."

_HOST_LABEL_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?$")


def _validate_hostname(host: str) -> str:
    if not host:
        raise ValueError("PUBLIC_SITE_ORIGIN must include a valid hostname.")
    try:
        addr = ipaddress.ip_address(host)
        return f"[{addr.compressed}]" if addr.version == 6 else str(addr)
    except ValueError:
        pass
    low = host.lower()
    if low.endswith("."):
        raise ValueError(f"PUBLIC_SITE_ORIGIN hostname must not end with '.': {host!r}")
    labels = low.split(".")
    if len(labels) < 1 or any(not _HOST_LABEL_RE.match(lbl) for lbl in labels):
        raise ValueError(f"Invalid hostname in PUBLIC_SITE_ORIGIN: {host!r}")
    return low


def resolve_site_origin(raw: str | None = None) -> str:
    """Strictly validate and normalize a configured public HTTPS origin.

    Matches `race-to-zero.github.io/src/config/site-origin.mjs` (`resolveSiteOrigin`):
    - Returns `CANONICAL_SITE_ORIGIN` only when `raw` is `None` or blank.
    - Rejects non-HTTPS schemes, credentials, subpaths, query strings, fragments,
      embedded whitespace/control chars, and malformed URLs or ports.
    """
    if raw is None:
        return CANONICAL_SITE_ORIGIN
    if not isinstance(raw, str):
        raise ValueError(f"PUBLIC_SITE_ORIGIN must be a string or None (got {type(raw).__name__}).")
    trimmed = raw.strip()
    if not trimmed:
        return CANONICAL_SITE_ORIGIN
    if any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in trimmed):
        raise ValueError(f"Invalid PUBLIC_SITE_ORIGIN URL: {trimmed!r}")

    parsed = urlsplit(trimmed)
    if parsed.scheme.lower() != "https":
        raise ValueError(
            f"PUBLIC_SITE_ORIGIN must use https:// (got {parsed.scheme!r})."
        )
    if not parsed.netloc:
        raise ValueError(f"PUBLIC_SITE_ORIGIN must include a valid hostname: {trimmed!r}")
    if parsed.username is not None or parsed.password is not None or "@" in parsed.netloc:
        raise ValueError("PUBLIC_SITE_ORIGIN must not contain credentials.")
    if parsed.query or parsed.fragment or "?" in trimmed or "#" in trimmed:
        raise ValueError("PUBLIC_SITE_ORIGIN must not contain query parameters or fragments.")
    if parsed.path not in ("", "/"):
        raise ValueError(
            f"PUBLIC_SITE_ORIGIN must be an origin without a subpath (got {parsed.path!r})."
        )

    try:
        port = parsed.port
    except ValueError as exc:
        raise ValueError(f"Invalid port in PUBLIC_SITE_ORIGIN: {trimmed!r}") from exc
    if port is not None and not (1 <= port <= 65535):
        raise ValueError(f"Invalid port in PUBLIC_SITE_ORIGIN: {port!r}")

    norm_host = _validate_hostname(parsed.hostname or "")
    port_suffix = f":{port}" if port is not None and port != 443 else ""
    return f"https://{norm_host}{port_suffix}/"
