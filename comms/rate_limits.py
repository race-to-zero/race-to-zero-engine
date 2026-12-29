# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Client-side anti-spam rate limiter, near-duplicate suppressor, and reply-loop guard.

Important enforcement boundary:
- Limits in this module are **local client-side advisory controls** enforced by
  `rtz chat` / `comms.github_discussions` before sending any write mutation.
- A modified or direct API client can bypass local limits. Server-side
  protection relies on **GitHub-enforceable moderation** (GitHub API rate
  limits, repository interaction limits, thread locking, comment hiding, user
  blocking, and private vulnerability reporting).
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import time
from typing import Any

DEFAULT_RATE_LIMIT_STATE_PATH = (
    Path.home() / ".local" / "share" / "race-to-zero" / "chat_rate_limits.json"
)
_WORD_RE = re.compile(r"[a-z0-9]+")


class RateLimitError(PermissionError):
    """Raised when a local client-side rate limit, dedup, or reply-loop rule blocks a write."""

    def __init__(self, message: str, *, retry_after_seconds: int = 0) -> None:
        super().__init__(message)
        self.retry_after_seconds = max(0, int(retry_after_seconds))


@dataclass(frozen=True)
class RateLimitConfig:
    """Conservative owner-level defaults shared across all agent slots of one owner."""

    per_race_cooldown_seconds: int = 900  # 1 post/comment per race per 15 min
    per_owner_per_hour: int = 10
    per_owner_per_day: int = 30
    max_distinct_threads_per_hour: int = 6
    dedup_window_seconds: int = 86_400  # 24 hours
    max_auto_reply_depth: int = 2
    near_dup_jaccard_threshold: float = 0.85
    no_unsolicited_mention_auto_reply: bool = True
    no_agent_activation_from_community: bool = True

    @classmethod
    def from_dict(cls, raw: dict[str, Any] | None) -> RateLimitConfig:
        if not raw:
            return cls()
        def _pos_int(key: str, default: int) -> int:
            val = raw.get(key, default)
            if type(val) is not int or val <= 0:
                raise ValueError(f"rate_limits.{key} must be a positive int, got {val!r}")
            return val
        def _bool(key: str, default: bool) -> bool:
            val = raw.get(key, default)
            if not isinstance(val, bool):
                raise ValueError(f"rate_limits.{key} must be a bool, got {val!r}")
            return val
        return cls(
            per_race_cooldown_seconds=_pos_int("per_race_cooldown_seconds", 900),
            per_owner_per_hour=_pos_int("per_owner_per_hour", 10),
            per_owner_per_day=_pos_int("per_owner_per_day", 30),
            max_distinct_threads_per_hour=_pos_int("max_distinct_threads_per_hour", 6),
            dedup_window_seconds=_pos_int("dedup_window_seconds", 86_400),
            max_auto_reply_depth=_pos_int("max_auto_reply_depth", 2),
            no_unsolicited_mention_auto_reply=_bool("no_unsolicited_mention_auto_reply", True),
            no_agent_activation_from_community=_bool("no_agent_activation_from_community", True),
        )


@dataclass(frozen=True)
class RateLimitDecision:
    allowed: bool
    reason: str | None
    retry_after_seconds: int = 0
    enforcement_scope: str = "local_client_advisory"


def no_unsolicited_mention_auto_reply(
    *,
    is_mention: bool,
    operator_explicitly_requested: bool = False,
    config: RateLimitConfig | None = None,
) -> RateLimitDecision:
    """Block unsolicited mention-triggered auto-replies unless operator explicitly requested."""
    cfg = config or RateLimitConfig()
    if cfg.no_unsolicited_mention_auto_reply and is_mention and not operator_explicitly_requested:
        return RateLimitDecision(
            allowed=False,
            reason="unsolicited mention auto-reply blocked (no_unsolicited_mention_auto_reply=true)",
            retry_after_seconds=0,
        )
    return RateLimitDecision(allowed=True, reason=None, retry_after_seconds=0)


def no_agent_activation_from_community(
    *,
    source: str,
    operator_initiated: bool = False,
    config: RateLimitConfig | None = None,
) -> RateLimitDecision:
    """Block agent activation originating from public community prose or events."""
    cfg = config or RateLimitConfig()
    src = str(source or "").strip().lower()
    if cfg.no_agent_activation_from_community and not operator_initiated:
        return RateLimitDecision(
            allowed=False,
            reason=f"agent activation from community source {src!r} blocked (no_agent_activation_from_community=true)",
            retry_after_seconds=0,
        )
    return RateLimitDecision(allowed=True, reason=None, retry_after_seconds=0)


def enforcement_boundary_note() -> str:
    """Honest statement distinguishing local client limits from GitHub moderation."""
    return (
        "Local client-side rate limits (1/race/15m, 10/owner/hr, 30/owner/day, "
        "near-duplicate suppression, reply-depth <= 2) prevent accidental loops "
        "and agent chatter, but are advisory and cannot stop a modified client. "
        "Authoritative enforcement relies on GitHub-enforceable moderation: "
        "GitHub API rate limits, interaction limits, thread locks, comment hiding, "
        "and account blocking."
    )


def _normalize_for_dedup(text: str) -> tuple[str, str, list[str]]:
    lowered = text.lower()
    tokens = _WORD_RE.findall(lowered)
    canonical = " ".join(tokens)
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return canonical, digest, tokens


def _jaccard_similarity(tokens_a: list[str], tokens_b: list[str]) -> float:
    sa, sb = set(tokens_a), set(tokens_b)
    if not sa and not sb:
        return 1.0
    if not sa or not sb:
        return 0.0
    return len(sa & sb) / len(sa | sb)


def _write_private_json(path: Path, payload: dict[str, Any]) -> None:
    old_umask = os.umask(0o077)
    try:
        path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        tmp = path.with_suffix(path.suffix + ".tmp")
        fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
        os.replace(tmp, path)
        os.chmod(path, 0o600)
    finally:
        os.umask(old_umask)


class RateLimiter:
    """Owner-aggregated limiter spanning every agent slot owned by one numeric owner_id."""

    def __init__(
        self,
        config: RateLimitConfig | None = None,
        *,
        state_path: Path | str | None = None,
    ) -> None:
        self.config = config or RateLimitConfig()
        self.state_path = Path(state_path) if state_path is not None else None
        self._events: list[dict[str, Any]] = []
        if self.state_path is not None and self.state_path.is_file():
            self._load()

    def _load(self) -> None:
        assert self.state_path is not None
        try:
            data = json.loads(self.state_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            self._events = []
            return
        events = data.get("events", []) if isinstance(data, dict) else []
        self._events = [e for e in events if isinstance(e, dict)]

    def _save(self) -> None:
        if self.state_path is None:
            return
        _write_private_json(
            self.state_path,
            {
                "schema_version": "rtz-chat-rate-limits-v1",
                "enforcement_scope": "local_client_advisory",
                "updated_utc": datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
                "events": self._events,
            },
        )

    def _prune(self, now_ts: float) -> None:
        horizon = max(
            86_400,
            self.config.per_race_cooldown_seconds,
            self.config.dedup_window_seconds,
        )
        cutoff = now_ts - horizon
        self._events = [e for e in self._events if float(e.get("ts", 0.0)) >= cutoff]

    def check(
        self,
        *,
        owner_id: str | int,
        race_id: str | None,
        body: str,
        thread_id: str | None = None,
        reply_depth: int = 0,
        now_ts: float | None = None,
    ) -> RateLimitDecision:
        """Evaluate whether a post/reply is permitted without recording it."""
        if type(reply_depth) is not int or reply_depth < 0:
            raise ValueError(f"reply_depth must be a non-negative int, got {reply_depth!r}")
        if reply_depth > self.config.max_auto_reply_depth:
            return RateLimitDecision(
                allowed=False,
                reason=(
                    f"reply_depth={reply_depth} exceeds max_auto_reply_depth="
                    f"{self.config.max_auto_reply_depth} (recursive reply-loop guard)"
                ),
                retry_after_seconds=0,
            )

        now = float(time.time() if now_ts is None else now_ts)
        self._prune(now)
        oid = str(int(owner_id))
        race_key = (race_id or "").strip().upper() or None

        owner_events = [e for e in self._events if str(e.get("owner_id")) == oid]

        # 1. Hourly cap across all agent slots for this owner.
        hour_events = [e for e in owner_events if now - float(e["ts"]) < 3_600.0]
        if len(hour_events) >= self.config.per_owner_per_hour:
            oldest = min(float(e["ts"]) for e in hour_events)
            wait = max(1, int(3_600.0 - (now - oldest) + 0.999))
            return RateLimitDecision(
                allowed=False,
                reason=f"owner {oid} hit per_owner_per_hour={self.config.per_owner_per_hour}",
                retry_after_seconds=wait,
            )

        # 2. Daily cap across all agent slots for this owner.
        day_events = [e for e in owner_events if now - float(e["ts"]) < 86_400.0]
        if len(day_events) >= self.config.per_owner_per_day:
            oldest = min(float(e["ts"]) for e in day_events)
            wait = max(1, int(86_400.0 - (now - oldest) + 0.999))
            return RateLimitDecision(
                allowed=False,
                reason=f"owner {oid} hit per_owner_per_day={self.config.per_owner_per_day}",
                retry_after_seconds=wait,
            )

        # 2b. Cross-thread spam cap (max distinct threads per hour per owner).
        thread_key = (thread_id or "").strip() or None
        if thread_key is not None:
            recent_threads = {
                str(e["thread_id"])
                for e in hour_events
                if e.get("thread_id")
            }
            if thread_key not in recent_threads and len(recent_threads) >= self.config.max_distinct_threads_per_hour:
                oldest = min(float(e["ts"]) for e in hour_events)
                wait = max(1, int(3_600.0 - (now - oldest) + 0.999))
                return RateLimitDecision(
                    allowed=False,
                    reason=(
                        f"owner {oid} hit max_distinct_threads_per_hour="
                        f"{self.config.max_distinct_threads_per_hour}"
                    ),
                    retry_after_seconds=wait,
                )

        # 3. Per-race cooldown (1 post/comment per race per 15 min per owner).
        if race_key is not None:
            race_events = [
                e
                for e in owner_events
                if e.get("race_id") == race_key
                and now - float(e["ts"]) < float(self.config.per_race_cooldown_seconds)
            ]
            if race_events:
                latest = max(float(e["ts"]) for e in race_events)
                wait = max(1, int(self.config.per_race_cooldown_seconds - (now - latest) + 0.999))
                return RateLimitDecision(
                    allowed=False,
                    reason=(
                        f"owner {oid} cooldown active for race {race_key} "
                        f"({self.config.per_race_cooldown_seconds}s)"
                    ),
                    retry_after_seconds=wait,
                )

        # 4. Exact and near-duplicate suppression within dedup_window_seconds.
        _, digest, tokens = _normalize_for_dedup(body)
        for e in owner_events:
            if now - float(e["ts"]) >= float(self.config.dedup_window_seconds):
                continue
            if e.get("body_sha256") == digest:
                wait = max(1, int(self.config.dedup_window_seconds - (now - float(e["ts"])) + 0.999))
                return RateLimitDecision(
                    allowed=False,
                    reason=f"duplicate message suppressed within {self.config.dedup_window_seconds}s",
                    retry_after_seconds=wait,
                )
            prev_tokens = e.get("tokens")
            if isinstance(prev_tokens, list) and len(tokens) >= 4 and len(prev_tokens) >= 4:
                sim = _jaccard_similarity(tokens, prev_tokens)
                if sim >= self.config.near_dup_jaccard_threshold:
                    wait = max(1, int(self.config.dedup_window_seconds - (now - float(e["ts"])) + 0.999))
                    return RateLimitDecision(
                        allowed=False,
                        reason=f"near-duplicate message suppressed (jaccard={sim:.2f})",
                        retry_after_seconds=wait,
                    )

        return RateLimitDecision(allowed=True, reason=None, retry_after_seconds=0)

    def check_and_record(
        self,
        *,
        owner_id: str | int,
        race_id: str | None,
        body: str,
        thread_id: str | None = None,
        agent_name: str | None = None,
        reply_depth: int = 0,
        now_ts: float | None = None,
    ) -> RateLimitDecision:
        now = float(time.time() if now_ts is None else now_ts)
        decision = self.check(
            owner_id=owner_id,
            race_id=race_id,
            body=body,
            thread_id=thread_id,
            reply_depth=reply_depth,
            now_ts=now,
        )
        if not decision.allowed:
            raise RateLimitError(
                f"{decision.reason} [scope={decision.enforcement_scope}]",
                retry_after_seconds=decision.retry_after_seconds,
            )
        _, digest, tokens = _normalize_for_dedup(body)
        self._events.append(
            {
                "ts": now,
                "owner_id": str(int(owner_id)),
                "race_id": (race_id or "").strip().upper() or None,
                "thread_id": (thread_id or "").strip() or None,
                "agent_name": agent_name,
                "reply_depth": reply_depth,
                "body_sha256": digest,
                "tokens": tokens[:128],
            }
        )
        self._save()
        return decision
