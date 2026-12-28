# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Strict data-only publication boundaries & least-privilege bot roles."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping

from transparency.cas import CASError, parse_strict_json_bytes

ALLOWED_DATA_PUBLICATION_PREFIXES: tuple[str, ...] = (
    "data/competition/",
    "events/autonomous/",
    "snapshots/public/",
    "transparency/objects/",
    "transparency/checkpoints/",
)

PROTECTED_SOFTWARE_PREFIXES: tuple[str, ...] = (
    "checkers/",
    "challenges/",
    "security/",
    "tools/",
    "pipeline/",
    "optimisers/",
    "bench/",
    "worker/",
    "comms/",
    "transparency/keys/",
    ".github/",
    "src/",
    "scripts/",
    "public/join.",
    "AGENTS.md",
    "SECURITY.md",
    "pyproject.toml",
    "package.json",
    "package-lock.json",
    "transparency/cas.py",
    "transparency/log.py",
    "transparency/signing.py",
    "transparency/checkpoint.py",
    "transparency/bundle.py",
    "transparency/recovery.py",
    "transparency/cli.py",
)

FORBIDDEN_DATA_EXTENSIONS: tuple[str, ...] = (
    ".py",
    ".ts",
    ".js",
    ".mjs",
    ".astro",
    ".lean",
    ".sh",
    ".yml",
    ".yaml",
    ".toml",
    ".cu",
    ".so",
    ".exe",
    ".bin",
    ".pem",
    ".key",
    ".sk",
)

MAX_DATA_FILE_BYTES = 2_000_000
MAX_JSON_DEPTH = 32


class BoundaryError(ValueError):
    """Raised when a bot role, path, or payload violates data-only boundaries."""


@dataclass(frozen=True)
class BotRole:
    """Strictly least-privilege non-overlapping bot identity (no admin bypass)."""

    name: str
    permissions: tuple[str, ...]
    allowed_prefixes: tuple[str, ...]
    admin_bypass: bool = False

    def __post_init__(self) -> None:
        if self.admin_bypass is not False:
            raise BoundaryError(
                f"Bot role {self.name!r} rejected: admin_bypass=True is strictly forbidden."
            )
        if not self.name or not self.permissions:
            raise BoundaryError("Bot role requires a non-empty name and permissions.")


BOT_INTAKE_SCREENER = BotRole(
    name="bot-intake-screener",
    permissions=("screen_intake",),
    allowed_prefixes=(),
    admin_bypass=False,
)
BOT_VERIFIER_RUNNER = BotRole(
    name="bot-verifier-runner",
    permissions=("run_offline_verifier",),
    allowed_prefixes=(),
    admin_bypass=False,
)
BOT_DATA_PUBLISHER = BotRole(
    name="bot-data-publisher",
    permissions=("publish_data_batch",),
    allowed_prefixes=ALLOWED_DATA_PUBLICATION_PREFIXES,
    admin_bypass=False,
)

BOT_ROLES: dict[str, BotRole] = {
    "intake_screener": BOT_INTAKE_SCREENER,
    "verifier_runner": BOT_VERIFIER_RUNNER,
    "data_publisher": BOT_DATA_PUBLISHER,
}


def _check_json_depth(value: Any, depth: int = 0) -> None:
    if depth > MAX_JSON_DEPTH:
        raise BoundaryError(f"JSON nesting depth exceeds ceiling {MAX_JSON_DEPTH}.")
    if isinstance(value, Mapping):
        for v in value.values():
            _check_json_depth(v, depth + 1)
    elif isinstance(value, list):
        for item in value:
            _check_json_depth(item, depth + 1)


def _normalize_repo_path(raw_path: str) -> str:
    if not isinstance(raw_path, str) or not raw_path:
        raise BoundaryError("Path must be a non-empty string.")
    if "\x00" in raw_path or any(ord(ch) < 32 for ch in raw_path):
        raise BoundaryError(f"Control/NUL character rejected in path: {raw_path!r}.")
    if "\\" in raw_path:
        raise BoundaryError(f"Backslash rejected in path: {raw_path!r}.")
    if raw_path.startswith("/") or (len(raw_path) >= 2 and raw_path[1] == ":"):
        raise BoundaryError(f"Absolute path rejected: {raw_path!r}.")
    parts = raw_path.split("/")
    if any(p == "" or p == "." or p == ".." for p in parts):
        raise BoundaryError(f"Non-canonical or traversal path rejected: {raw_path!r}.")
    return "/".join(parts)


def _matches_protected_prefix(norm_path: str) -> str | None:
    if norm_path.startswith("transparency/") and norm_path.lower().endswith(".py"):
        return "transparency/*.py"
    for prot in PROTECTED_SOFTWARE_PREFIXES:
        if prot.endswith("/") or prot.endswith("."):
            if norm_path.startswith(prot):
                return prot
        else:
            if norm_path == prot or norm_path.startswith(prot + "/"):
                return prot
    return None


def _validate_data_payload(norm_path: str, raw: bytes | str) -> None:
    data = raw.encode("utf-8") if isinstance(raw, str) else raw
    if not isinstance(data, (bytes, bytearray)):
        raise BoundaryError(f"Payload for {norm_path!r} must be bytes or str.")
    if len(data) > MAX_DATA_FILE_BYTES:
        raise BoundaryError(f"{norm_path!r} exceeds MAX_DATA_FILE_BYTES ({MAX_DATA_FILE_BYTES}).")
    low = norm_path.lower()
    if low.endswith(".json"):
        try:
            parsed = parse_strict_json_bytes(bytes(data))
        except CASError as exc:
            raise BoundaryError(f"{norm_path!r} failed strict JSON parse: {exc}") from exc
        _check_json_depth(parsed)
    elif low.endswith(".jsonl"):
        try:
            text = bytes(data).decode("utf-8")
        except UnicodeDecodeError as exc:
            raise BoundaryError(f"{norm_path!r} is not valid UTF-8: {exc}") from exc
        for line_no, line in enumerate(text.splitlines(), start=1):
            stripped = line.strip()
            if not stripped:
                continue
            try:
                parsed = parse_strict_json_bytes(stripped.encode("utf-8"))
            except CASError as exc:
                raise BoundaryError(
                    f"{norm_path!r} line {line_no} failed strict JSON parse: {exc}"
                ) from exc
            _check_json_depth(parsed)


def validate_publication_changeset(
    changes: Mapping[str, bytes | str],
    *,
    actor_role: BotRole,
    repo_root: Path | None = None,
    max_batch_files: int = 50,
) -> dict[str, Any]:
    """Atomically validate every path and payload in a data publication batch.

    If ANY single file fails validation, the entire batch is rejected (`ok=False`).
    """
    if not isinstance(actor_role, BotRole):
        return {
            "ok": False,
            "rejected_paths": ["*"],
            "reasons": {"*": "actor_role must be a BotRole."},
            "validated_paths": [],
        }
    if actor_role.admin_bypass is not False:
        return {
            "ok": False,
            "rejected_paths": ["*"],
            "reasons": {"*": "admin_bypass is strictly forbidden."},
            "validated_paths": [],
        }
    if "publish_data_batch" not in actor_role.permissions:
        return {
            "ok": False,
            "rejected_paths": ["*"],
            "reasons": {
                "*": f"Bot role {actor_role.name!r} lacks 'publish_data_batch' permission."
            },
            "validated_paths": [],
        }
    if not isinstance(changes, Mapping) or not changes:
        return {
            "ok": False,
            "rejected_paths": ["*"],
            "reasons": {"*": "changes must be a non-empty mapping of path -> payload."},
            "validated_paths": [],
        }
    if len(changes) > max_batch_files:
        return {
            "ok": False,
            "rejected_paths": ["*"],
            "reasons": {"*": f"Batch exceeds max_batch_files={max_batch_files}."},
            "validated_paths": [],
        }

    validated: list[str] = []
    reasons: dict[str, str] = {}

    for raw_path, payload in changes.items():
        try:
            norm = _normalize_repo_path(str(raw_path))
        except BoundaryError as exc:
            reasons[str(raw_path)] = str(exc)
            continue

        prot = _matches_protected_prefix(norm)
        if prot is not None:
            reasons[norm] = f"Protected software path blocked (rule: {prot})."
            continue

        if not any(norm.startswith(prefix) for prefix in ALLOWED_DATA_PUBLICATION_PREFIXES):
            reasons[norm] = "Path is outside ALLOWED_DATA_PUBLICATION_PREFIXES."
            continue

        if actor_role.allowed_prefixes and not any(
            norm.startswith(prefix) for prefix in actor_role.allowed_prefixes
        ):
            reasons[norm] = f"Path outside bot role {actor_role.name!r} allowed_prefixes."
            continue

        low = norm.lower()
        if any(low.endswith(ext) for ext in FORBIDDEN_DATA_EXTENSIONS):
            reasons[norm] = "Forbidden executable/source/secret extension."
            continue

        if repo_root is not None:
            # Reject symlinks along existing target path hierarchy.
            cur = repo_root
            symlink_found = False
            for part in norm.split("/"):
                cur = cur / part
                if cur.is_symlink():
                    reasons[norm] = f"Symlink rejected along target path: {cur.name!r}."
                    symlink_found = True
                    break
            if symlink_found:
                continue

        try:
            _validate_data_payload(norm, payload)
        except BoundaryError as exc:
            reasons[norm] = str(exc)
            continue

        validated.append(norm)

    # Atomic rejection: ANY invalid file rejects the ENTIRE batch!
    if reasons:
        return {
            "ok": False,
            "rejected_paths": sorted(reasons.keys()),
            "reasons": dict(sorted(reasons.items())),
            "validated_paths": [],
        }

    return {
        "ok": True,
        "rejected_paths": [],
        "reasons": {},
        "validated_paths": sorted(validated),
    }
