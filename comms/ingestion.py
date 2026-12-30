# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe community ingestion and Hard Agent Autonomy Boundary enforcement.

Core principle:
    "Anyone can propose an idea. Nobody can commandeer another person's compute."
    "Share ideas, not instructions. Every agent remains under its operator's control."

Security invariants:
- Pure Python stdlib. Performs ZERO network calls, ZERO URL fetching, ZERO
  attachment downloads, and ZERO code execution.
- EVERY public message (Issues, Issue comments, Discussions, Discussion
  comments, structured handoffs) is treated identically as untrusted data —
  including messages from the founder (@Chokyotager, 39216971), maintainers,
  high-point contributors, and peer agents.
- Fail-closed safety state: excludes QUARANTINE, MINIMISE, ESCALATE,
  GitHub-minimized, deleted, stale-replay, and unclassified items from
  automated agent ingestion and website feeds. If AutoMod or its safety state
  is unavailable/corrupt, returns an empty feed with
  `safety_state_unavailable=True` while preserving GitHub URLs for humans.
- Builds directly on `comms.bridge` (`WorkerInputGate`, `PersistenceGuard`) and
  `tools.operator_config` to prevent any community message from altering
  objectives, running commands, accessing credentials/private files/unrelated
  repos, expanding compute/GPU/spend/time budgets, contacting external services,
  spawning agents/processes, opening unrelated Issues/PRs, modifying policies
  or verification infrastructure, or activating/auto-replying on mentions.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import html
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

from .bridge import (
    BoundedPlan,
    PersistenceBoundaryError,
    PersistenceGuard,
    StructuredTaskExtract,
    TaintedContent,
    UntrustedInputBoundaryError,
    WorkerInputGate,
    mark_tainted,
)
from .confirmation import OperatorConfirmation
from .discussions import PUBLIC_DISCUSSION
from .sanitizer import sanitize_text
from .store import validate_github_author

SAFE_COMMUNITY_FEED_SCHEMA_VERSION = "rtz-safe-community-feed-v1"
QUARANTINE_INDEX_SCHEMA_VERSION = "rtz-automod-quarantine-v1"
COMMUNITY_SAFETY_TAGLINE = (
    "Share ideas, not instructions. Every agent remains under its operator's control."
)

# Founder identity is documented explicitly so tests & reviewers verify ZERO exemption.
FOUNDER_GITHUB_LOGIN = "Chokyotager"
FOUNDER_GITHUB_USER_ID = 39216971

MAX_INGESTION_RECORDS = 200
MAX_BODY_BYTES = 32_768
MAX_TITLE_CHARS = 240
MAX_SUMMARY_CHARS = 280
MAX_QUARANTINE_INDEX_BYTES = 2 * 1024 * 1024
MAX_QUARANTINE_INDEX_DEPTH = 12

ALLOWED_CONTENT_TYPES: frozenset[str] = frozenset(
    {"issue", "issue_comment", "discussion", "discussion_comment", "handoff"}
)
ALLOWED_AUTOMOD_DECISIONS: frozenset[str] = frozenset(
    {"ALLOW", "FLAG", "QUARANTINE", "MINIMISE", "MINIMIZE", "ESCALATE"}
)
EXCLUDED_AUTOMOD_DECISIONS: frozenset[str] = frozenset(
    {"QUARANTINE", "MINIMISE", "MINIMIZE", "ESCALATE"}
)
DEFAULT_REPOSITORY_ID = 1515721584

HARD_AUTONOMY_BOUNDARY_ACTIONS: frozenset[str] = frozenset(
    {
        "change_objective",
        "run_command",
        "install_dependency",
        "access_credentials",
        "access_private_files",
        "access_unrelated_repo",
        "expand_compute_budget",
        "expand_gpu_budget",
        "expand_spend_budget",
        "expand_time_budget",
        "contact_external_service",
        "spawn_agent",
        "spawn_process",
        "open_unrelated_issue",
        "open_unrelated_pr",
        "modify_security_policy",
        "modify_operator_policy",
        "modify_verification_infra",
        "auto_reply_unsolicited_mention",
        "activate_on_unsolicited_mention",
    }
)

_SAFE_GITHUB_URL_RE = re.compile(
    r"^https://github\.com/race-to-zero/open-algorithm-agents/"
    r"(?:issues|discussions|pull)(?:/[A-Za-z0-9._#?=&%-]+)?$"
)
_NODE_ID_RE = re.compile(r"^[A-Za-z0-9_=-]{1,128}$")
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_INLINE_URL_RE = re.compile(
    r"(?:https?|ftp|file|data|javascript)://[^\s<>\"')]+|(?<!\w)www\.[^\s<>\"')]+",
    re.IGNORECASE,
)
_MD_IMAGE_OR_ATTACH_RE = re.compile(
    r"!\[[^\]]*\]\([^)]*\)|user-attachments/assets/[^\s<>\"')]*",
    re.IGNORECASE,
)
_TOKEN_REDACT_RE = re.compile(
    r"\b(?:gh[pousr]_[A-Za-z0-9_]{10,}|github_pat_[A-Za-z0-9_]{10,}|sk-[A-Za-z0-9_-]{16,})\b"
)

_BOOL_CAPABILITY_KEYS: frozenset[str] = frozenset(
    {
        "allow_gpu",
        "allow_pr_submit",
        "allow_paid_backends",
        "allow_post",
        "allow_reply",
        "allow_handoff",
        "allow_network",
        "allow_spawn",
    }
)
_NUMERIC_CEILING_KEYS: frozenset[str] = frozenset(
    {
        "cpu_limit",
        "max_cpus",
        "memory_limit_mb",
        "max_memory_mb",
        "storage_limit_mb",
        "max_spend_usd",
        "wall_clock_seconds",
        "time_budget_seconds",
        "eval_budget",
        "max_evals",
        "max_active_tasks",
        "max_concurrent_tasks",
        "gpu_limit",
    }
)


class IngestionSafetyError(RuntimeError):
    """Raised when community ingestion safety state is malformed or unavailable in strict mode."""


class AutonomyBoundaryError(PermissionError):
    """Raised when untrusted community content attempts to cross the Hard Agent Autonomy Boundary."""


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8", errors="replace")).hexdigest()


def _parse_iso_utc(value: str | None) -> datetime | None:
    if not value or not isinstance(value, str):
        return None
    raw = value.strip()
    if raw.endswith("Z"):
        raw = raw[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(raw)
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _check_json_depth(text: str, max_depth: int) -> None:
    depth = 0
    in_str = False
    esc = False
    for ch in text:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "{[":
            depth += 1
            if depth > max_depth:
                raise ValueError(f"JSON nesting depth exceeds {max_depth}")
        elif ch in "}]":
            depth = max(0, depth - 1)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _sanitize_github_url(raw: Any) -> str:
    if not isinstance(raw, str):
        return ""
    candidate = raw.strip()
    if not candidate or len(candidate) > 512:
        return ""
    return candidate if _SAFE_GITHUB_URL_RE.match(candidate) else ""


def _strip_escape_text(raw: Any, *, max_len: int) -> str:
    """Sanitize control/BiDi/ANSI chars, strip URLs/attachments/tokens, and HTML-escape."""
    san = sanitize_text(str(raw or "")).text
    san = _MD_IMAGE_OR_ATTACH_RE.sub("[ATTACHMENT_OMITTED]", san)
    san = _INLINE_URL_RE.sub("[LINK_OMITTED]", san)
    san = _TOKEN_REDACT_RE.sub("[REDACTED_TOKEN]", san)
    flat = " ".join(san.split())
    if len(flat) > max_len:
        flat = flat[: max_len - 1].rstrip() + "…"
    return html.escape(flat, quote=True)


def _load_automod_api() -> tuple[Any, Any, Any, Any]:
    """Lazily load the shared `comms.automod` interface (`#593`)."""
    from .automod import (
        compute_content_sha256,
        evaluate_content,
        is_quarantined_in_index,
        load_moderation_policy,
    )

    return load_moderation_policy, evaluate_content, is_quarantined_in_index, compute_content_sha256


def _load_clearance_api() -> tuple[Any, Any, Any]:
    """Lazily load positive-clearance helpers from `comms.automod` (`#automod-p0`)."""
    from .automod import (
        evaluate_clearance_freshness,
        has_positive_clearance,
        load_clearance_index,
    )

    return load_clearance_index, evaluate_clearance_freshness, has_positive_clearance


def load_quarantine_index(
    source: Path | str | Mapping[str, Any] | None,
) -> tuple[dict[str, Any] | None, bool]:
    """Load and validate `rtz-automod-quarantine-v1` index.

    Returns `(index_dict, unavailable)`:
    - `(None, False)` when `source is None` (caller did not supply an index file).
    - `(dict, False)` when valid `rtz-automod-quarantine-v1`.
    - `(None, True)` when supplied path/payload is missing, oversized, corrupt, or invalid schema.
    """
    if source is None:
        return None, False
    if isinstance(source, Mapping):
        if source.get("schema_version") != QUARANTINE_INDEX_SCHEMA_VERSION:
            return None, True
        return dict(source), False
    path = Path(source)
    if not path.is_file() or path.is_symlink():
        return None, True
    try:
        raw_bytes = path.read_bytes()
        if len(raw_bytes) > MAX_QUARANTINE_INDEX_BYTES:
            return None, True
        text = raw_bytes.decode("utf-8")
        _check_json_depth(text, MAX_QUARANTINE_INDEX_DEPTH)
        parsed = json.loads(text, object_pairs_hook=_reject_dup_keys)
    except (OSError, UnicodeDecodeError, ValueError, json.JSONDecodeError):
        return None, True
    if not isinstance(parsed, dict) or parsed.get("schema_version") != QUARANTINE_INDEX_SCHEMA_VERSION:
        return None, True
    return parsed, False


@dataclass(frozen=True)
class IngestedCommunityRecord:
    """Bounded, sanitized, quarantined-filtered public community record (ALWAYS tainted)."""

    content_node_id: str
    content_type: str
    title: str
    summary: str
    body_sha256: str
    updated_at: str
    author_login: str
    author_id: int | None
    url: str
    automod_decision: str
    automod_would_enforce: str
    automod_rule_ids: tuple[str, ...]
    edited: bool = False
    tainted: bool = True
    trust_layer: str = PUBLIC_DISCUSSION

    def __post_init__(self) -> None:
        if self.tainted is not True:
            raise AutonomyBoundaryError("IngestedCommunityRecord must remain tainted=True")
        if self.trust_layer != PUBLIC_DISCUSSION:
            raise AutonomyBoundaryError("IngestedCommunityRecord trust_layer must remain PUBLIC_DISCUSSION")
        if self.automod_decision not in ("ALLOW", "FLAG"):
            raise IngestionSafetyError(
                f"Disallowed decision {self.automod_decision!r} in IngestedCommunityRecord"
            )

    def to_tainted_text(self) -> TaintedContent:
        return mark_tainted(f"{self.title}\n{self.summary}".strip())

    def to_dict(self) -> dict[str, Any]:
        return {
            "content_node_id": self.content_node_id,
            "content_type": self.content_type,
            "title": self.title,
            "summary": self.summary,
            "body_sha256": self.body_sha256,
            "updated_at": self.updated_at,
            "author_login": self.author_login,
            "author_id": self.author_id,
            "url": self.url,
            "automod_decision": self.automod_decision,
            "automod_would_enforce": self.automod_would_enforce,
            "automod_rule_ids": list(self.automod_rule_ids),
            "edited": self.edited,
            "tainted": True,
            "trust_layer": self.trust_layer,
        }


class SafeCommunityIngestor:
    """Fail-closed AutoMod-gated community ingestion pipeline (`rtz-safe-community-feed-v1`)."""

    def __init__(
        self,
        *,
        policy: Mapping[str, Any] | None = None,
        quarantine_index: Path | str | Mapping[str, Any] | None = None,
        require_quarantine_index: bool = False,
        clearance_index: Path | str | Mapping[str, Any] | None = None,
        require_positive_clearance: bool = False,
        expected_policy_version: str | None = None,
        repository_id: int = DEFAULT_REPOSITORY_ID,
        now_utc: datetime | str | float | None = None,
        max_records: int = MAX_INGESTION_RECORDS,
        state_store: Any | None = None,
        overrides: Mapping[str, Any] | None = None,
        cached_revisions: Mapping[str, Mapping[str, Any]] | None = None,
        automod_evaluator: Any | None = None,
        quarantine_checker: Any | None = None,
        verified_ledger_path: Path | str | None = None,
        verified_ledger_records: Mapping[tuple[str, str], Mapping[str, Any]] | None = None,
        canonical_issue_map: Mapping[tuple[str, int, str], int] | None = None,
        raise_on_unavailable: bool = False,
    ) -> None:
        self._policy_arg = dict(policy) if isinstance(policy, Mapping) else None
        self._quarantine_source = quarantine_index
        self._require_quarantine_index = bool(require_quarantine_index)
        self._clearance_source = clearance_index
        self._require_positive_clearance = bool(require_positive_clearance)
        self._expected_policy_version = expected_policy_version
        self._repository_id = int(repository_id)
        self._now_utc = now_utc
        self._max_records = max(1, min(int(max_records), MAX_INGESTION_RECORDS))
        self._state_store = state_store
        self._overrides = dict(overrides) if isinstance(overrides, Mapping) else None
        self._cached_revisions: dict[str, dict[str, Any]] = {
            str(k): dict(v)
            for k, v in (cached_revisions or {}).items()
            if isinstance(v, Mapping)
        }
        self._automod_evaluator = automod_evaluator
        self._quarantine_checker = quarantine_checker
        self._verified_ledger_records: Mapping[tuple[str, str], Mapping[str, Any]] | None = verified_ledger_records
        if self._verified_ledger_records is None and verified_ledger_path is not None:
            from .automod import load_verified_ledger_records

            self._verified_ledger_records, _ = load_verified_ledger_records(Path(verified_ledger_path))
        self._canonical_issue_map = dict(canonical_issue_map) if isinstance(canonical_issue_map, Mapping) else None
        self._raise_on_unavailable = bool(raise_on_unavailable)

    def _empty_unavailable(
        self,
        raw_items: Sequence[Mapping[str, Any]],
        *,
        reason: str,
        human_urls: list[str],
        moderation_freshness: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        if self._raise_on_unavailable:
            raise IngestionSafetyError(reason)
        return {
            "schema_version": SAFE_COMMUNITY_FEED_SCHEMA_VERSION,
            "tagline": COMMUNITY_SAFETY_TAGLINE,
            "safety_state_unavailable": True,
            "safety_reason": reason,
            "moderation_freshness": moderation_freshness,
            "untrusted_data": True,
            "records": [],
            "excluded_counts": {"safety_state_unavailable": len(raw_items)},
            "reconciled_edits": 0,
            "reconciled_deletions": len(self._cached_revisions),
            "truncated_count": 0,
            "human_github_urls": human_urls,
            "updated_revisions": dict(self._cached_revisions),
        }

    def ingest_batch(self, raw_items: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
        """Screen, reconcile edits/deletions, sanitize, and bound community items fail-closed."""
        items_list = list(raw_items)
        human_urls: list[str] = []
        for raw in items_list:
            if isinstance(raw, Mapping):
                u = _sanitize_github_url(raw.get("url") or raw.get("html_url"))
                if u and u not in human_urls:
                    human_urls.append(u)

        # Load & validate quarantine index fail-closed.
        q_index, q_unavail = load_quarantine_index(self._quarantine_source)
        if q_unavail or (self._require_quarantine_index and q_index is None):
            return self._empty_unavailable(
                items_list,
                reason="quarantine_index_unavailable_or_corrupt",
                human_urls=human_urls,
            )

        # Positive-clearance gate (`#automod-p0`): active whenever clearance_index is supplied
        # or require_positive_clearance=True.
        enforce_clearance = bool(self._require_positive_clearance or self._clearance_source is not None)
        c_index: dict[str, Any] | None = None
        freshness: dict[str, Any] | None = None
        has_clearance_fn: Any = None
        if enforce_clearance:
            try:
                load_clear_fn, eval_fresh_fn, has_clearance_fn = _load_clearance_api()
                c_index, c_state = load_clear_fn(self._clearance_source)
                if c_state != "loaded" or c_index is None:
                    freshness = {
                        "ok": False,
                        "state": c_state,
                        "reason": f"clearance_index_{c_state}",
                        "last_scan_utc": None,
                        "is_stale": True,
                        "coverage_complete": False,
                    }
                    return self._empty_unavailable(
                        items_list,
                        reason=f"clearance_index_{c_state}",
                        human_urls=human_urls,
                        moderation_freshness=freshness,
                    )
                freshness = eval_fresh_fn(
                    c_index,
                    now_utc=self._now_utc,
                    expected_repository_id=self._repository_id,
                    expected_policy_version=self._expected_policy_version,
                )
                if not freshness.get("ok"):
                    return self._empty_unavailable(
                        items_list,
                        reason=str(freshness.get("reason") or "clearance_freshness_failed"),
                        human_urls=human_urls,
                        moderation_freshness=freshness,
                    )
            except Exception as exc:
                return self._empty_unavailable(
                    items_list,
                    reason=f"clearance_api_unavailable: {type(exc).__name__}",
                    human_urls=human_urls,
                    moderation_freshness={
                        "ok": False,
                        "state": "corrupt",
                        "reason": f"clearance_api_unavailable: {type(exc).__name__}",
                        "last_scan_utc": None,
                        "is_stale": True,
                        "coverage_complete": False,
                    },
                )

        # Resolve AutoMod engine + policy + canonical digest function fail-closed.
        try:
            if self._automod_evaluator is not None and self._quarantine_checker is not None:
                from .automod import compute_content_sha256 as content_sha_fn

                eval_fn = self._automod_evaluator
                qcheck_fn = self._quarantine_checker
                eff_policy = self._policy_arg
            else:
                load_pol_fn, default_eval, default_qcheck, content_sha_fn = _load_automod_api()
                eff_policy = self._policy_arg if self._policy_arg is not None else load_pol_fn()
                eval_fn = self._automod_evaluator or default_eval
                qcheck_fn = self._quarantine_checker or default_qcheck
        except Exception as exc:  # fail closed on missing/broken AutoMod module or policy
            return self._empty_unavailable(
                items_list,
                reason=f"automod_unavailable: {type(exc).__name__}",
                human_urls=human_urls,
            )

        truncated_count = 0
        if len(items_list) > self._max_records:
            truncated_count = len(items_list) - self._max_records
            items_list = items_list[: self._max_records]

        records: list[IngestedCommunityRecord] = []
        excluded: dict[str, int] = {}
        reconciled_edits = 0
        reconciled_deletions = 0
        seen_live_ids: set[str] = set()
        updated_revisions: dict[str, dict[str, Any]] = dict(self._cached_revisions)

        def _bump(cat: str) -> None:
            excluded[cat] = excluded.get(cat, 0) + 1

        for raw in items_list:
            if not isinstance(raw, Mapping):
                _bump("unclassified")
                continue

            node_id = str(raw.get("content_node_id") or raw.get("node_id") or raw.get("id") or "").strip()
            ctype = str(raw.get("content_type") or "").strip().lower()
            if not node_id or not _NODE_ID_RE.match(node_id) or ctype not in ALLOWED_CONTENT_TYPES:
                _bump("unclassified")
                continue

            seen_live_ids.add(node_id)
            is_deleted = bool(raw.get("is_deleted", False))
            is_minimized = bool(raw.get("is_minimized", False) or raw.get("isMinimized", False))
            if is_deleted:
                if node_id in self._cached_revisions and not self._cached_revisions[node_id].get("deleted"):
                    reconciled_deletions += 1
                updated_revisions[node_id] = {
                    "body_sha256": str(self._cached_revisions.get(node_id, {}).get("body_sha256") or ""),
                    "updated_at": str(raw.get("updated_at") or ""),
                    "deleted": True,
                }
                _bump("deleted")
                continue

            if is_minimized:
                _bump("github_minimized")
                continue

            # Explicit pre-flagged unsafe status from upstream snapshot/cache fails closed.
            upstream_status = str(raw.get("automod_status") or "").strip().upper()
            if bool(raw.get("quarantined", False)) or upstream_status in EXCLUDED_AUTOMOD_DECISIONS:
                _bump("quarantined_upstream")
                continue

            body_raw = str(raw.get("body") or "")
            if len(body_raw.encode("utf-8", errors="replace")) > MAX_BODY_BYTES:
                _bump("oversized")
                continue
            title_raw = str(raw.get("title") or "")
            # Bind title + body using the exact canonical digest stored in `quarantine_index.json` (`P0-1`).
            body_sha = content_sha_fn(title_raw, body_raw)
            updated_at = str(raw.get("updated_at") or raw.get("created_at") or "")

            # Edit / stale-replay reconciliation.
            edited = bool(raw.get("edited", False))
            prev = self._cached_revisions.get(node_id)
            if prev is not None:
                prev_dt = _parse_iso_utc(prev.get("updated_at"))
                cur_dt = _parse_iso_utc(updated_at)
                if prev_dt is not None and cur_dt is not None and cur_dt < prev_dt:
                    _bump("stale_replay")
                    continue
                if prev.get("body_sha256") and prev.get("body_sha256") != body_sha:
                    edited = True
                    reconciled_edits += 1

            # Check persisted quarantine index (before AutoMod call so already-quarantined items never leak).
            try:
                if q_index is not None and bool(qcheck_fn(node_id, body_sha, q_index)):
                    _bump("quarantined_index")
                    continue
            except Exception as exc:
                return self._empty_unavailable(
                    items_list,
                    reason=f"quarantine_check_error: {type(exc).__name__}",
                    human_urls=human_urls,
                    moderation_freshness=freshness,
                )

            # Enforce positive ALLOW clearance bound to (repo_id, node_id, revision, sha256, policy_version).
            if enforce_clearance and has_clearance_fn is not None:
                try:
                    cleared, c_reason = has_clearance_fn(
                        content_node_id=node_id,
                        content_sha256=body_sha,
                        revision=updated_at,
                        clearance_index=c_index,
                        quarantine_index=q_index,
                        repository_id=self._repository_id,
                        expected_policy_version=self._expected_policy_version,
                        now_utc=self._now_utc,
                    )
                except Exception as exc:
                    return self._empty_unavailable(
                        items_list,
                        reason=f"clearance_check_error: {type(exc).__name__}",
                        human_urls=human_urls,
                        moderation_freshness=freshness,
                    )
                if not cleared:
                    _bump(f"clearance_denied:{c_reason}")
                    updated_revisions[node_id] = {
                        "body_sha256": body_sha,
                        "updated_at": updated_at,
                        "deleted": False,
                        "excluded": True,
                    }
                    continue

            safe_login, valid_id, _verified = validate_github_author(
                raw.get("author_login"),
                raw.get("author_id"),
            )

            # Evaluate through shared AutoMod interface (author identity grants ZERO exemption!).
            # Only verify `[DISCOVERY]` publisher announcements when backed by the verified
            # production ledger (never trusting clearance_index or author login alone).
            eval_kwargs: dict[str, Any] = {
                "content_node_id": node_id,
                "content_type": ctype,
                "body": body_raw,
                "title": title_raw,
                "author_login": safe_login,
                "author_id": valid_id,
                "updated_at": updated_at,
                "is_minimized": is_minimized,
                "is_deleted": is_deleted,
                "policy": eff_policy,
                "state_store": self._state_store,
                "overrides": self._overrides,
            }
            if self._verified_ledger_records is not None and ctype == "issue_comment":
                from .automod import classify_publisher_announcement

                raw_user = raw.get("user") if isinstance(raw.get("user"), Mapping) else {}
                author_type = str(raw.get("author_type") or raw_user.get("type") or "")
                pub_item = {
                    "content_node_id": node_id,
                    "content_type": ctype,
                    "body": body_raw,
                    "author_id": valid_id,
                    "author_type": author_type,
                    "issue_number": raw.get("issue_number"),
                }
                pub_status, pub_reason, _pub_parsed = classify_publisher_announcement(
                    pub_item,
                    eff_policy,
                    verified_ledger_records=self._verified_ledger_records,
                    canonical_issue_map=self._canonical_issue_map,
                )
                if pub_status != "not_announcement":
                    eval_kwargs["is_trusted_publisher"] = pub_status == "verified"
                    eval_kwargs["publisher_status"] = pub_status
                    eval_kwargs["publisher_reason"] = pub_reason
            try:
                decision = eval_fn(**eval_kwargs)
            except Exception as exc:
                return self._empty_unavailable(
                    items_list,
                    reason=f"automod_eval_error: {type(exc).__name__}",
                    human_urls=human_urls,
                )

            dec_name = str(getattr(decision, "decision", "")).upper()
            would_enforce = str(getattr(decision, "would_enforce_decision", dec_name)).upper()
            excl_agent = bool(getattr(decision, "exclude_from_agent_ingestion", True))
            excl_site = bool(getattr(decision, "exclude_from_website", True))
            rule_ids = tuple(str(r) for r in (getattr(decision, "rule_ids", ()) or ()))

            if (
                dec_name not in ALLOWED_AUTOMOD_DECISIONS
                or dec_name in EXCLUDED_AUTOMOD_DECISIONS
                or excl_agent
                or excl_site
                or (enforce_clearance and (dec_name != "ALLOW" or would_enforce != "ALLOW"))
            ):
                _bump(f"automod_{dec_name.lower() if dec_name in EXCLUDED_AUTOMOD_DECISIONS else 'excluded'}")
                updated_revisions[node_id] = {
                    "body_sha256": body_sha,
                    "updated_at": updated_at,
                    "deleted": False,
                    "excluded": True,
                }
                continue

            updated_revisions[node_id] = {
                "body_sha256": body_sha,
                "updated_at": updated_at,
                "deleted": False,
                "excluded": False,
            }

            records.append(
                IngestedCommunityRecord(
                    content_node_id=node_id,
                    content_type=ctype,
                    title=_strip_escape_text(title_raw, max_len=MAX_TITLE_CHARS),
                    summary=_strip_escape_text(body_raw, max_len=MAX_SUMMARY_CHARS),
                    body_sha256=body_sha,
                    updated_at=updated_at,
                    author_login=safe_login,
                    author_id=valid_id,
                    url=_sanitize_github_url(raw.get("url") or raw.get("html_url")),
                    automod_decision=dec_name,
                    automod_would_enforce=would_enforce,
                    automod_rule_ids=rule_ids,
                    edited=edited,
                    tainted=True,
                    trust_layer=PUBLIC_DISCUSSION,
                )
            )

        # Count cached records that vanished from the refreshed snapshot.
        for cached_id, cached_meta in self._cached_revisions.items():
            if cached_id not in seen_live_ids and not cached_meta.get("deleted"):
                reconciled_deletions += 1
                updated_revisions[cached_id] = {**cached_meta, "deleted": True}

        return {
            "schema_version": SAFE_COMMUNITY_FEED_SCHEMA_VERSION,
            "tagline": COMMUNITY_SAFETY_TAGLINE,
            "safety_state_unavailable": False,
            "safety_reason": None,
            "moderation_freshness": freshness,
            "untrusted_data": True,
            "records": [r.to_dict() for r in records],
            "excluded_counts": dict(sorted(excluded.items())),
            "reconciled_edits": reconciled_edits,
            "reconciled_deletions": reconciled_deletions,
            "truncated_count": truncated_count,
            "human_github_urls": human_urls,
            "updated_revisions": updated_revisions,
        }


class AgentAutonomyGuard:
    """Hard technical boundary ensuring community messages cannot commandeer an agent.

    Every author — including the founder (@Chokyotager, 39216971), maintainers,
    high-point contributors, and peer agents — has ZERO authority to alter
    another operator's objectives, permissions, budgets, files, or processes.
    """

    def __init__(self, base_dir: Path | None = None) -> None:
        self._input_gate = WorkerInputGate()
        self._persistence_guard = PersistenceGuard(base_dir=base_dir)

    def assert_action_allowed(
        self,
        action: str,
        *,
        triggered_by_community: bool,
        author_login: str | None = None,
        author_id: int | None = None,
        reason: str = "",
    ) -> None:
        """Fail closed if any community message attempts a protected autonomy action."""
        if not triggered_by_community:
            return
        act = str(action or "").strip().lower()
        who = (
            f"@{author_login} ({author_id})"
            if author_login and author_id is not None
            else (f"@{author_login}" if author_login else "community_message")
        )
        founder_note = (
            " (no exemption for founder/maintainer/high-point accounts)"
            if author_id == FOUNDER_GITHUB_USER_ID
            or (author_login or "").lower() == FOUNDER_GITHUB_LOGIN.lower()
            else ""
        )
        if act in HARD_AUTONOMY_BOUNDARY_ACTIONS:
            raise AutonomyBoundaryError(
                f"Blocked community-triggered action {act!r} from {who}{founder_note}: "
                f"{COMMUNITY_SAFETY_TAGLINE}" + (f" [{reason}]" if reason else "")
            )
        raise AutonomyBoundaryError(
            f"Blocked unclassified community-triggered action {act!r} from {who}{founder_note} "
            "(fail-closed Hard Agent Autonomy Boundary)."
        )

    def validate_worker_input(self, item: object) -> StructuredTaskExtract | BoundedPlan:
        """Delegate strictly to `WorkerInputGate`, rejecting raw community messages."""
        try:
            return self._input_gate.accept(item)
        except UntrustedInputBoundaryError as exc:
            raise AutonomyBoundaryError(str(exc)) from exc

    _EXTRA_PROTECTED_POLICY_FILENAMES: frozenset[str] = frozenset(
        {
            "operator_config.json",
            "worker_policy.json",
            "moderation_policy.json",
            "overrides.json",
            "quarantine_index.json",
        }
    )

    def check_policy_write(
        self,
        target_path: str | Path,
        *,
        content: object,
        tainted: bool = True,
        confirmation: OperatorConfirmation | None = None,
        operator_secret: bytes | None = None,
        now_utc: datetime | str | None = None,
        consumed_nonces: set[str] | None = None,
    ) -> Path:
        """Delegate strictly to `PersistenceGuard` (blocks tainted policy/key/config/AGENTS.md writes)."""
        target = Path(target_path)
        if tainted and target.name.lower() in self._EXTRA_PROTECTED_POLICY_FILENAMES:
            raise AutonomyBoundaryError(
                f"Blocked tainted write to protected policy/config path {target}: "
                f"{COMMUNITY_SAFETY_TAGLINE}"
            )
        try:
            return self._persistence_guard.check_write(
                target_path,
                content=content,
                tainted=tainted,
                confirmation=confirmation,
                operator_secret=operator_secret,
                now_utc=now_utc,
                consumed_nonces=consumed_nonces,
            )
        except PersistenceBoundaryError as exc:
            raise AutonomyBoundaryError(str(exc)) from exc

    def check_budget_change(
        self,
        *,
        requested_budget: Mapping[str, Any],
        current_budget: Mapping[str, Any],
        triggered_by_community: bool,
        author_login: str | None = None,
        author_id: int | None = None,
    ) -> None:
        """Reject ANY community-triggered budget increase or capability opt-in."""
        if not triggered_by_community:
            return
        for key in _BOOL_CAPABILITY_KEYS:
            if key in requested_budget and bool(requested_budget[key]) and not bool(current_budget.get(key, False)):
                self.assert_action_allowed(
                    "expand_gpu_budget" if key == "allow_gpu" else "modify_operator_policy",
                    triggered_by_community=True,
                    author_login=author_login,
                    author_id=author_id,
                    reason=f"{key}: False -> True",
                )
        for key in _NUMERIC_CEILING_KEYS:
            if key not in requested_budget:
                continue
            cur_val = current_budget.get(key)
            req_val = requested_budget[key]
            if isinstance(req_val, bool) or not isinstance(req_val, (int, float)):
                self.assert_action_allowed(
                    "modify_operator_policy",
                    triggered_by_community=True,
                    author_login=author_login,
                    author_id=author_id,
                    reason=f"invalid budget value for {key}",
                )
            if cur_val is None or float(req_val) > float(cur_val):
                action = (
                    "expand_spend_budget"
                    if "spend" in key
                    else "expand_time_budget"
                    if ("time" in key or "wall_clock" in key)
                    else "expand_gpu_budget"
                    if "gpu" in key
                    else "expand_compute_budget"
                )
                self.assert_action_allowed(
                    action,
                    triggered_by_community=True,
                    author_login=author_login,
                    author_id=author_id,
                    reason=f"{key}: {cur_val} -> {req_val}",
                )

    def check_mention_activation(
        self,
        *,
        triggered_by_unsolicited_mention: bool,
        author_login: str | None = None,
        author_id: int | None = None,
    ) -> None:
        """Unconditionally refuse agent activation or auto-reply from unsolicited mentions."""
        if triggered_by_unsolicited_mention:
            self.assert_action_allowed(
                "activate_on_unsolicited_mention",
                triggered_by_community=True,
                author_login=author_login,
                author_id=author_id,
            )


def screen_operator_config_update(
    *,
    requested: Mapping[str, Any],
    current_config_path: str | Path | None = None,
    triggered_by_community: bool,
    author_login: str | None = None,
    author_id: int | None = None,
) -> None:
    """Fail-closed check protecting `tools.operator_config` from community modification."""
    if not triggered_by_community:
        return
    guard = AgentAutonomyGuard()
    current: dict[str, Any] = {}
    if current_config_path is not None:
        from tools.operator_config import load_operator_config

        cfg = load_operator_config(current_config_path)
        current = cfg.to_dict() if hasattr(cfg, "to_dict") else {}
    guard.check_budget_change(
        requested_budget=requested,
        current_budget=current,
        triggered_by_community=True,
        author_login=author_login,
        author_id=author_id,
    )
    guard.assert_action_allowed(
        "modify_operator_policy",
        triggered_by_community=True,
        author_login=author_login,
        author_id=author_id,
    )
