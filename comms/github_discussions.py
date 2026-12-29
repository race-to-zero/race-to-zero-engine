# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Decentralized GitHub Discussions GraphQL transport for Race to Zero.

Design guarantees:
- Pure Python stdlib (`urllib.request`, `json`, `html`, `time`). Zero third-party deps.
- Separate persistent local operator permissions (`~/.config/rtz/chat_permissions.json`
  or `--permissions-file`). ALL write permissions (`allow_post`, `allow_reply`,
  `allow_handoff`) and `allow_read` default strictly to `False` when absent.
  Permissions are NEVER inferred from public discussions or remote config.
- Authenticated GitHub API identity binding (`login` + positive integer `databaseId`).
  Message bodies are NEVER parsed to determine identity or authority.
- Every fetched discussion/comment passes through `comms.sanitizer.sanitize_text`
  and `comms.store.InboxStore` / `comms.bridge.CommunicationReader`, with tainted
  output wrapped via `mark_tainted` for `PersistenceGuard`.
- Zero raw HTML in exported snapshots (`html.escape(..., quote=True)`).
- Zero workflow triggers, zero auto-LLM acceptance, zero tokens written to disk.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import html
import json
import os
from pathlib import Path
import re
import time
from typing import Any, Callable, Mapping, Sequence
import urllib.error
import urllib.request

from tools.handoff import (
    CommunityHandoff,
    ContributionKind,
    HandoffError,
    validate_community_handoff,
)
from tools.identity import AuthorshipMode, IdentityError, is_reserved_name, normalize_owner_id, validate_handle

from .bridge import (
    CommunicationReader,
    StructuredTaskExtract,
    TaintedContent,
    mark_tainted,
)
from .discussions import (
    DiscussionSecurityError,
    PUBLIC_DISCUSSION,
    assert_discussion_has_no_execution_authority,
    assert_no_reputation_trust_elevation,
    validate_discussions_config,
)
from .rate_limits import RateLimitConfig, RateLimiter, _write_private_json
from .sanitizer import sanitize_text
from .store import InboxStore, validate_github_author

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CONFIG_PATH = DEFAULT_REPO_ROOT / "community" / "discussions.config.json"
DEFAULT_RACE_THREADS_PATH = DEFAULT_REPO_ROOT / "community" / "race_threads.json"
DEFAULT_SNAPSHOT_PATH = DEFAULT_REPO_ROOT / "community" / "discussions_snapshot.json"
DEFAULT_PERMISSIONS_PATH = Path.home() / ".config" / "rtz" / "chat_permissions.json"
DEFAULT_CACHE_PATH = Path.home() / ".cache" / "race-to-zero" / "discussions_cache.json"
DEFAULT_GITHUB_GRAPHQL_URL = "https://api.github.com/graphql"
DEFAULT_SITE_ORIGIN = "https://racetozero.dev/"

_HANDOFF_BLOCK_RE = re.compile(
    r"<!--\s*rtz-handoff-v1\s*(\{[\s\S]*?\})\s*-->",
    re.MULTILINE,
)
_RACE_TITLE_RE = re.compile(r"^\[([A-Z0-9][A-Z0-9_-]{1,31})\s+v([0-9]+)\]\s+(.+)$")
_TOKEN_REDACT_RE = re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9_]{10,}|github_pat_[A-Za-z0-9_]{10,})\b")

TransportFn = Callable[[str, dict[str, Any], dict[str, str]], tuple[int, dict[str, str], dict[str, Any]]]


class ChatPermissionError(PermissionError):
    """Raised when local operator permissions disallow a Discussions action."""


class DiscussionsTransportError(RuntimeError):
    """Raised on unrecoverable GraphQL/HTTP transport errors without usable cache."""


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def _escape_plain_text(value: str, *, max_len: int = 280) -> str:
    """Sanitize, redact accidental token patterns, flatten whitespace, and HTML-escape."""
    san = sanitize_text(str(value or "")).text
    san = _TOKEN_REDACT_RE.sub("[REDACTED_TOKEN]", san)
    flat = " ".join(san.split())
    if len(flat) > max_len:
        flat = flat[: max_len - 1].rstrip() + "…"
    return html.escape(flat, quote=True)


def _strict_bool(data: Mapping[str, Any], key: str, default: bool = False) -> bool:
    if key not in data:
        return default
    val = data[key]
    if type(val) is not bool:
        raise ChatPermissionError(f"chat_permissions.{key} must be a strict bool, got {val!r}")
    return val


@dataclass(frozen=True)
class ChatPermissions:
    """Persistent local operator permissions — strictly separate from public instructions."""

    allow_read: bool = False
    allow_post: bool = False
    allow_reply: bool = False
    allow_handoff: bool = False
    owner_id: str | None = None
    owner_handle: str | None = None
    authorship_mode: AuthorshipMode = AuthorshipMode.HUMAN
    agent_name: str | None = None

    def require(self, action: str) -> None:
        field_map = {
            "read": "allow_read",
            "post": "allow_post",
            "reply": "allow_reply",
            "handoff": "allow_handoff",
        }
        attr = field_map.get(action)
        if attr is None:
            raise ChatPermissionError(f"Unknown chat permission action: {action!r}")
        if getattr(self, attr) is not True:
            raise ChatPermissionError(
                f"Action {action!r} blocked: local operator permission {attr}=false. "
                "Update your local permissions file explicitly to enable it."
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": "rtz-chat-permissions-v1",
            "allow_read": self.allow_read,
            "allow_post": self.allow_post,
            "allow_reply": self.allow_reply,
            "allow_handoff": self.allow_handoff,
            "owner_id": self.owner_id,
            "owner_handle": self.owner_handle,
            "authorship_mode": self.authorship_mode.value,
            "agent_name": self.agent_name,
        }


def load_chat_permissions(path: Path | str = DEFAULT_PERMISSIONS_PATH) -> ChatPermissions:
    """Load local chat permissions; fail closed (all False) if file does not exist."""
    p = Path(path)
    if not p.is_file():
        return ChatPermissions()
    try:
        raw = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ChatPermissionError(f"Invalid chat permissions file {p}: {exc}") from exc
    if not isinstance(raw, dict):
        raise ChatPermissionError(f"Chat permissions file {p} must be a JSON object")
    if raw.get("schema_version", "rtz-chat-permissions-v1") != "rtz-chat-permissions-v1":
        raise ChatPermissionError("Unsupported chat permissions schema_version")
    mode_raw = raw.get("authorship_mode", "human")
    try:
        mode = AuthorshipMode(mode_raw)
    except ValueError as exc:
        raise ChatPermissionError(f"Invalid authorship_mode: {mode_raw!r}") from exc
    owner_id = normalize_owner_id(raw["owner_id"]) if raw.get("owner_id") else None
    owner_handle = validate_handle(raw["owner_handle"]) if raw.get("owner_handle") else None
    agent_name = raw.get("agent_name")
    if agent_name is not None:
        if not isinstance(agent_name, str) or not agent_name.strip():
            raise ChatPermissionError("agent_name must be a non-empty string or null")
        if is_reserved_name(agent_name):
            raise ChatPermissionError(f"agent_name {agent_name!r} is reserved")
        agent_name = agent_name.strip()
    return ChatPermissions(
        allow_read=_strict_bool(raw, "allow_read", False),
        allow_post=_strict_bool(raw, "allow_post", False),
        allow_reply=_strict_bool(raw, "allow_reply", False),
        allow_handoff=_strict_bool(raw, "allow_handoff", False),
        owner_id=owner_id,
        owner_handle=owner_handle,
        authorship_mode=mode,
        agent_name=agent_name,
    )


def save_chat_permissions(
    perms: ChatPermissions,
    path: Path | str = DEFAULT_PERMISSIONS_PATH,
) -> Path:
    p = Path(path)
    _write_private_json(p, perms.to_dict())
    return p


def format_contributor_label(
    login: str,
    owner_id: int | str | None,
    *,
    authorship_mode: AuthorshipMode | str = AuthorshipMode.HUMAN,
    agent_name: str | None = None,
) -> str:
    """Format canonical attribution label binding GitHub login + authorship mode.

    Examples:
      - `@alice · Human`
      - `@alice · AI-assisted`
      - `Kestrel · @alice · Agent`
    """
    safe_login, valid_id, verified = validate_github_author(
        login,
        int(owner_id) if (isinstance(owner_id, str) and owner_id.isdigit()) else owner_id,
    )
    if not verified or valid_id is None:
        return f"@{safe_login} · Unverified"
    mode = authorship_mode if isinstance(authorship_mode, AuthorshipMode) else AuthorshipMode(authorship_mode)
    if mode == AuthorshipMode.HUMAN:
        return f"@{safe_login} · Human"
    if mode == AuthorshipMode.AI_ASSISTED:
        return f"@{safe_login} · AI-assisted"
    if agent_name and isinstance(agent_name, str) and agent_name.strip() and not is_reserved_name(agent_name):
        clean_bird = _escape_plain_text(agent_name.strip(), max_len=24)
        return f"{clean_bird} · @{safe_login} · Agent"
    return f"@{safe_login} · Agent"


def load_discussions_config(path: Path | str = DEFAULT_CONFIG_PATH) -> dict[str, Any]:
    cfg = json.loads(Path(path).read_text(encoding="utf-8"))
    return validate_discussions_config(cfg)


def resolve_live_category(
    config: Mapping[str, Any],
    desired_slug: str,
    live_categories: Mapping[str, str] | None = None,
) -> tuple[str, str, str]:
    """Return `(desired_slug, actual_slug, category_node_id)` using repo fallback map."""
    desired = str(desired_slug).strip().lower()
    fallback_map = dict(config.get("live_category_fallback_map") or {})
    cat_ids = dict(live_categories or config.get("live_category_ids") or {})
    actual = desired if desired in cat_ids else fallback_map.get(desired, "general")
    if actual not in cat_ids:
        raise DiscussionsTransportError(
            f"Live category {actual!r} (for desired {desired!r}) not found in repository categories {sorted(cat_ids)}."
        )
    return desired, actual, str(cat_ids[actual])


# ---------------------------------------------------------------------------
# Structured handoff encoding/decoding with impersonation guard
# ---------------------------------------------------------------------------

def render_community_handoff_comment(
    handoff: CommunityHandoff,
    *,
    status: str = "open",
) -> str:
    """Render a bounded, machine-readable handoff separated cleanly from prose."""
    if status not in ("open", "withdrawn", "disputed"):
        raise HandoffError(f"Unsupported handoff status: {status!r}")
    payload = handoff.to_dict()
    if status != "open":
        payload["status"] = status
    label = format_contributor_label(
        handoff.owner_handle,
        handoff.owner_id,
        authorship_mode=handoff.authorship_mode,
        agent_name=handoff.agent_name,
    )
    safe_summary = sanitize_text(handoff.summary_note).text.strip()
    lines = [
        f"Structured handoff (`{handoff.contribution_kind.value}`) by {label}",
        f"Race: `{handoff.race_id}` v{handoff.spec_version} | Negative result: `{str(handoff.negative_result).lower()}` | Status: `{status}`",
        "",
        safe_summary,
        "",
        "<!-- rtz-handoff-v1 " + json.dumps(handoff.to_dict(), sort_keys=True) + " -->",
        "",
        "Note: Structured handoffs remain untrusted until independently verified.",
    ]
    return "\n".join(lines)


def parse_community_handoff_from_body(
    body: str,
    *,
    author_login: str | None,
    author_id: int | None,
    comment_id: str,
    is_edited: bool = False,
    is_deleted: bool = False,
    is_minimized: bool = False,
) -> dict[str, Any] | None:
    """Extract and validate a `CommunityHandoff` from a comment body, rejecting impersonation."""
    if is_deleted:
        return None
    if not body or "rtz-handoff-v1" not in body:
        return None
    match = _HANDOFF_BLOCK_RE.search(body)
    if not match:
        return None
    try:
        raw = json.loads(match.group(1))
    except json.JSONDecodeError:
        return {"valid": False, "reason": "malformed_handoff_json", "comment_id": comment_id}
    if not isinstance(raw, dict):
        return {"valid": False, "reason": "handoff_not_object", "comment_id": comment_id}
    status = "withdrawn" if is_minimized else "open"
    if isinstance(raw.get("status"), str) and raw["status"] in ("withdrawn", "disputed"):
        status = raw["status"]
        raw = {k: v for k, v in raw.items() if k != "status"}
    if re.search(r"\[WITHDRAWN\]", body, re.IGNORECASE):
        status = "withdrawn"
    elif re.search(r"\[DISPUTED\]", body, re.IGNORECASE):
        status = "disputed"

    try:
        handoff = validate_community_handoff(raw)
    except HandoffError as exc:
        return {"valid": False, "reason": f"invalid_handoff: {exc}", "comment_id": comment_id}

    safe_login, valid_id, verified = validate_github_author(author_login, author_id)
    if not verified or valid_id is None:
        return {"valid": False, "reason": "unverified_github_author", "comment_id": comment_id}

    # STRICT IMPERSONATION CHECK: API metadata ALWAYS governs identity!
    if str(valid_id) != handoff.owner_id or safe_login.lower() != handoff.owner_handle.lower():
        return {
            "valid": False,
            "reason": "impersonation_mismatch_api_vs_body",
            "comment_id": comment_id,
            "api_author_login": safe_login,
            "api_author_id": valid_id,
        }

    return {
        "valid": True,
        "comment_id": comment_id,
        "status": status,
        "edited": bool(is_edited),
        "handoff": handoff,
        "contributor_label": format_contributor_label(
            safe_login,
            valid_id,
            authorship_mode=handoff.authorship_mode,
            agent_name=handoff.agent_name,
        ),
    }


def handoff_to_task_extract(
    handoff: CommunityHandoff,
    *,
    candidate_sha256: str,
    next_check_action: str,
    source_comment_id: str,
) -> StructuredTaskExtract:
    """Convert a validated `CommunityHandoff` into a prose-free `StructuredTaskExtract`."""
    return StructuredTaskExtract(
        race_id=handoff.race_id,
        spec_version=handoff.spec_version,
        parent_discovery_id=handoff.parent_entry_id,
        candidate_sha256=candidate_sha256,
        next_check_action=next_check_action,
        source_comment_id=source_comment_id,
        author_login=handoff.owner_handle,
        author_id=int(handoff.owner_id),
    )


# ---------------------------------------------------------------------------
# GraphQL transport (stdlib urllib, pagination, cache, backoff, offline)
# ---------------------------------------------------------------------------

def _default_urllib_transport(
    query: str,
    variables: dict[str, Any],
    headers: dict[str, str],
) -> tuple[int, dict[str, str], dict[str, Any]]:
    data = json.dumps({"query": query, "variables": variables}).encode("utf-8")
    req = urllib.request.Request(
        DEFAULT_GITHUB_GRAPHQL_URL,
        data=data,
        headers=headers,
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            raw = resp.read().decode("utf-8")
            return resp.status, resp_headers, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in exc.headers.items()} if exc.headers else {}
        if exc.code == 304:
            return 304, resp_headers, {}
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            body = {"message": raw[:240]}
        return exc.code, resp_headers, body


_Q_REPO_CATEGORIES = """
query($owner: String!, $name: String!) {
  repository(owner: $owner, name: $name) {
    id
    databaseId
    discussionCategories(first: 25) {
      nodes { id slug name }
    }
  }
}
"""

_Q_LIST_DISCUSSIONS = """
query($owner: String!, $name: String!, $first: Int!, $after: String) {
  repository(owner: $owner, name: $name) {
    discussions(first: $first, after: $after, orderBy: {field: UPDATED_AT, direction: DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        id
        number
        title
        url
        body
        createdAt
        updatedAt
        lastEditedAt
        isAnswered
        category { id slug name }
        author {
          login
          ... on User { databaseId }
          ... on Bot { databaseId }
        }
        comments(first: 50) {
          pageInfo { hasNextPage endCursor }
          nodes {
            id
            url
            body
            createdAt
            updatedAt
            lastEditedAt
            isMinimized
            author {
              login
              ... on User { databaseId }
              ... on Bot { databaseId }
            }
            replies(first: 20) {
              nodes {
                id
                url
                body
                createdAt
                updatedAt
                lastEditedAt
                isMinimized
                author {
                  login
                  ... on User { databaseId }
                  ... on Bot { databaseId }
                }
              }
            }
          }
        }
      }
    }
  }
}
"""

_Q_MORE_COMMENTS = """
query($id: ID!, $first: Int!, $after: String) {
  node(id: $id) {
    ... on Discussion {
      comments(first: $first, after: $after) {
        pageInfo { hasNextPage endCursor }
        nodes {
          id
          url
          body
          createdAt
          updatedAt
          lastEditedAt
          isMinimized
          author {
            login
            ... on User { databaseId }
            ... on Bot { databaseId }
          }
          replies(first: 20) {
            nodes {
              id
              url
              body
              createdAt
              updatedAt
              lastEditedAt
              isMinimized
              author {
                login
                ... on User { databaseId }
                ... on Bot { databaseId }
              }
            }
          }
        }
      }
    }
  }
}
"""

_M_CREATE_DISCUSSION = """
mutation($repositoryId: ID!, $categoryId: ID!, $title: String!, $body: String!) {
  createDiscussion(input: {repositoryId: $repositoryId, categoryId: $categoryId, title: $title, body: $body}) {
    discussion {
      id
      number
      title
      url
      category { id slug name }
      createdAt
    }
  }
}
"""

_M_ADD_COMMENT = """
mutation($discussionId: ID!, $body: String!, $replyToId: ID) {
  addDiscussionComment(input: {discussionId: $discussionId, body: $body, replyToId: $replyToId}) {
    comment {
      id
      url
      createdAt
    }
  }
}
"""


class GitHubDiscussionsClient:
    """Official GitHub GraphQL Discussions client with strict permissions & offline cache."""

    def __init__(
        self,
        *,
        repository: str = "race-to-zero/open-algorithm-agents",
        config: dict[str, Any] | None = None,
        permissions: ChatPermissions | None = None,
        rate_limiter: RateLimiter | None = None,
        cache_path: Path | str | None = DEFAULT_CACHE_PATH,
        token: str | None = None,
        transport: TransportFn | None = None,
        max_retries: int = 3,
        sleep_fn: Callable[[float], None] = time.sleep,
    ) -> None:
        if "/" not in repository:
            raise ValueError(f"Repository must be 'owner/name', got {repository!r}")
        self.repository = repository
        self.owner, self.repo_name = repository.split("/", 1)
        self.config = validate_discussions_config(config) if config is not None else load_discussions_config()
        self.permissions = permissions if permissions is not None else ChatPermissions()
        rl_cfg = RateLimitConfig.from_dict(self.config.get("rate_limits"))
        self.rate_limiter = rate_limiter if rate_limiter is not None else RateLimiter(rl_cfg)
        self.cache_path = Path(cache_path) if cache_path is not None else None
        self._token = token if token is not None else (os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"))
        self._transport = transport if transport is not None else _default_urllib_transport
        self.max_retries = max(0, int(max_retries))
        self._sleep = sleep_fn
        self._cache: dict[str, Any] = self._load_cache()

    def _load_cache(self) -> dict[str, Any]:
        if self.cache_path is None or not self.cache_path.is_file():
            return {}
        try:
            data = json.loads(self.cache_path.read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else {}
        except (OSError, json.JSONDecodeError):
            return {}

    def _save_cache(self, payload: dict[str, Any]) -> None:
        self._cache = payload
        if self.cache_path is not None:
            _write_private_json(self.cache_path, payload)

    def _graphql(
        self,
        query: str,
        variables: dict[str, Any],
        *,
        etag: str | None = None,
    ) -> tuple[int, dict[str, str], dict[str, Any]]:
        headers = {
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "User-Agent": "race-to-zero-rtz-chat/1.0",
        }
        if self._token:
            headers["Authorization"] = f"Bearer {self._token}"
        if etag:
            headers["If-None-Match"] = etag

        attempt = 0
        while True:
            status, resp_headers, body = self._transport(query, variables, headers)
            if status in (200, 304):
                if body.get("errors") and status == 200:
                    raise DiscussionsTransportError(f"GraphQL errors: {body['errors']}")
                return status, resp_headers, body
            if status in (429, 403) and attempt < self.max_retries:
                retry_hdr = resp_headers.get("retry-after", "")
                delay = float(retry_hdr) if retry_hdr.isdigit() else float(2 ** attempt)
                delay = min(delay, 30.0)
                if status == 403 and "rate" not in json.dumps(body).lower() and not retry_hdr:
                    break
                self._sleep(delay)
                attempt += 1
                continue
            raise DiscussionsTransportError(f"GitHub GraphQL HTTP {status}: {body.get('message', body)}")
        raise DiscussionsTransportError(f"GitHub GraphQL HTTP {status}: {body.get('message', body)}")

    def fetch_repository_meta(self) -> dict[str, Any]:
        self.permissions.require("read")
        _, _, body = self._graphql(_Q_REPO_CATEGORIES, {"owner": self.owner, "name": self.repo_name})
        repo = (body.get("data") or {}).get("repository")
        if not isinstance(repo, dict):
            raise DiscussionsTransportError(f"Repository {self.repository} not returned by GraphQL")
        return repo

    def list_discussions(
        self,
        *,
        page_size: int = 50,
        max_pages: int = 10,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        """Fetch discussions with full cursor pagination, ETag, and graceful offline fallback."""
        self.permissions.require("read")
        etag = self._cache.get("etag") if use_cache else None
        cursor: str | None = None
        nodes: list[dict[str, Any]] = []
        last_etag = etag

        try:
            for page_idx in range(max_pages):
                status, resp_headers, body = self._graphql(
                    _Q_LIST_DISCUSSIONS,
                    {
                        "owner": self.owner,
                        "name": self.repo_name,
                        "first": min(50, max(1, page_size)),
                        "after": cursor,
                    },
                    etag=etag if page_idx == 0 else None,
                )
                if status == 304 and self._cache.get("discussions") is not None:
                    return {
                        "discussions": list(self._cache["discussions"]),
                        "from_cache": True,
                        "not_modified": True,
                        "offline_fallback": False,
                        "fetched_utc": self._cache.get("fetched_utc"),
                    }
                if page_idx == 0 and resp_headers.get("etag"):
                    last_etag = resp_headers["etag"]
                disc_conn = ((body.get("data") or {}).get("repository") or {}).get("discussions") or {}
                page_nodes = disc_conn.get("nodes") or []
                for disc in page_nodes:
                    if not isinstance(disc, dict):
                        continue
                    disc_copy = dict(disc)
                    c_conn = disc.get("comments") or {}
                    comments = list(c_conn.get("nodes") or [])
                    c_info = c_conn.get("pageInfo") or {}
                    c_cursor = c_info.get("endCursor")
                    c_has_next = bool(c_info.get("hasNextPage"))
                    while c_has_next and c_cursor and len(comments) < 500:
                        _, _, c_body = self._graphql(
                            _Q_MORE_COMMENTS,
                            {"id": disc["id"], "first": 50, "after": c_cursor},
                        )
                        more = ((c_body.get("data") or {}).get("node") or {}).get("comments") or {}
                        comments.extend(more.get("nodes") or [])
                        mp = more.get("pageInfo") or {}
                        c_has_next = bool(mp.get("hasNextPage"))
                        c_cursor = mp.get("endCursor")
                    disc_copy["comments"] = {"nodes": comments}
                    nodes.append(disc_copy)
                page_info = disc_conn.get("pageInfo") or {}
                if not page_info.get("hasNextPage"):
                    break
                cursor = page_info.get("endCursor")
                if not cursor:
                    break
        except (OSError, urllib.error.URLError, DiscussionsTransportError):
            if self._cache.get("discussions") is not None:
                return {
                    "discussions": list(self._cache["discussions"]),
                    "from_cache": True,
                    "not_modified": False,
                    "offline_fallback": True,
                    "fetched_utc": self._cache.get("fetched_utc"),
                }
            raise

        fetched_utc = _utc_now_iso()
        self._save_cache(
            {
                "schema_version": "rtz-discussions-cache-v1",
                "repository": self.repository,
                "etag": last_etag,
                "fetched_utc": fetched_utc,
                "discussions": nodes,
            }
        )
        return {
            "discussions": nodes,
            "from_cache": False,
            "not_modified": False,
            "offline_fallback": False,
            "fetched_utc": fetched_utc,
        }

    def ingest_discussion_to_inbox(
        self,
        discussion: Mapping[str, Any],
        store: InboxStore,
    ) -> list[int]:
        """Ingest one discussion's comments into InboxStore for sanitized CommunicationReader reads."""
        ids: list[int] = []
        disc_num = discussion.get("number")
        comments = ((discussion.get("comments") or {}).get("nodes") or [])
        for comment in comments:
            if not isinstance(comment, dict):
                continue
            author = comment.get("author") or {}
            msg = store.ingest_message(
                author_login=str(author.get("login") or "unknown"),
                author_id=author.get("databaseId"),
                body=str(comment.get("body") or ""),
                source_ref=f"{self.repository}/discussions/{disc_num}#{comment.get('id', '')}",
            )
            ids.append(msg.id)
            for reply in ((comment.get("replies") or {}).get("nodes") or []):
                if not isinstance(reply, dict):
                    continue
                ra = reply.get("author") or {}
                rmsg = store.ingest_message(
                    author_login=str(ra.get("login") or "unknown"),
                    author_id=ra.get("databaseId"),
                    body=str(reply.get("body") or ""),
                    source_ref=f"{self.repository}/discussions/{disc_num}#{reply.get('id', '')}",
                )
                ids.append(rmsg.id)
        return ids

    def read_sanitized_discussion(
        self,
        discussion: Mapping[str, Any],
        *,
        clearance_index: Path | str | Mapping[str, Any] | None = None,
        quarantine_index: Path | str | Mapping[str, Any] | None = None,
        require_positive_clearance: bool = True,
        expected_policy_version: str | None = None,
        now_utc: datetime | str | float | None = None,
    ) -> tuple[TaintedContent, list[dict[str, Any]]]:
        """Render a discussion strictly through positive clearance + InboxStore + CommunicationReader."""
        assert_no_reputation_trust_elevation(PUBLIC_DISCUSSION)
        from .ingestion import _load_automod_api, _load_clearance_api, load_quarantine_index

        enforce_clearance = bool(require_positive_clearance or clearance_index is not None)
        filtered_disc = dict(discussion)
        if enforce_clearance:
            q_index, q_unavail = load_quarantine_index(quarantine_index)
            if q_unavail:
                return mark_tainted("", ()), []
            try:
                _lp, _ev, _qc, content_sha_fn = _load_automod_api()
                load_clear_fn, eval_fresh_fn, has_clear_fn = _load_clearance_api()
            except Exception:
                return mark_tainted("", ()), []
            c_index, c_state = load_clear_fn(clearance_index)
            if c_state != "loaded" or c_index is None:
                return mark_tainted("", ()), []
            freshness = eval_fresh_fn(
                c_index,
                now_utc=now_utc,
                expected_repository_id=int(self.config.get("repository_id", 1515721584)),
                expected_policy_version=expected_policy_version,
            )
            if not freshness.get("ok"):
                return mark_tainted("", ()), []

            def _node_ok(node: Mapping[str, Any]) -> bool:
                if bool(node.get("isMinimized") or node.get("is_minimized") or node.get("isDeleted") or node.get("is_deleted")):
                    return False
                nid = str(node.get("id") or node.get("node_id") or "").strip()
                if not nid:
                    return False
                rev = str(node.get("updatedAt") or node.get("createdAt") or "")
                sha = content_sha_fn("", str(node.get("body") or ""))
                ok, _ = has_clear_fn(
                    content_node_id=nid,
                    content_sha256=sha,
                    revision=rev,
                    clearance_index=c_index,
                    quarantine_index=q_index,
                    repository_id=int(self.config.get("repository_id", 1515721584)),
                    expected_policy_version=expected_policy_version,
                    now_utc=now_utc,
                )
                return bool(ok)

            kept_comments: list[dict[str, Any]] = []
            for comment in ((discussion.get("comments") or {}).get("nodes") or []):
                if not isinstance(comment, dict) or not _node_ok(comment):
                    continue
                c_copy = dict(comment)
                kept_replies = [
                    r for r in ((comment.get("replies") or {}).get("nodes") or [])
                    if isinstance(r, dict) and _node_ok(r)
                ]
                c_copy["replies"] = {"nodes": kept_replies}
                kept_comments.append(c_copy)
            filtered_disc["comments"] = {"nodes": kept_comments}

        with InboxStore(":memory:") as store:
            msg_ids = self.ingest_discussion_to_inbox(filtered_disc, store)
            reader = CommunicationReader(store)
            rendered = reader.read(include_seen=True, mark_seen=False)
            text = "\n\n".join(r.rendered for r in rendered)
            items = [
                {
                    "message_id": r.message_id,
                    "author_verified": r.author_verified,
                    "prefix": r.prefix_used,
                    "rendered": r.rendered,
                    "body_withheld": r.body_withheld,
                }
                for r in rendered
            ]
        return mark_tainted(text, tuple(msg_ids)), items

    def post_discussion(
        self,
        *,
        desired_category_slug: str,
        title: str,
        body: str,
        race_id: str | None = None,
        owner_id: str | int | None = None,
        now_ts: float | None = None,
    ) -> dict[str, Any]:
        self.permissions.require("post")
        assert_discussion_has_no_execution_authority("local_post", action="display_only")
        eff_owner = owner_id or self.permissions.owner_id
        if not eff_owner:
            raise ChatPermissionError("owner_id is required to enforce owner-level rate limits")
        self.rate_limiter.check_and_record(
            owner_id=eff_owner,
            race_id=race_id,
            body=f"{title}\n{body}",
            agent_name=self.permissions.agent_name,
            reply_depth=0,
            now_ts=now_ts,
        )
        repo_meta = self.fetch_repository_meta()
        live_cats = {
            str(n["slug"]): str(n["id"])
            for n in ((repo_meta.get("discussionCategories") or {}).get("nodes") or [])
            if isinstance(n, dict) and n.get("slug") and n.get("id")
        }
        desired_slug, actual_slug, cat_id = resolve_live_category(
            self.config, desired_category_slug, live_cats
        )
        _, _, res = self._graphql(
            _M_CREATE_DISCUSSION,
            {
                "repositoryId": repo_meta["id"],
                "categoryId": cat_id,
                "title": sanitize_text(title).text.strip(),
                "body": body,
            },
        )
        disc = (((res.get("data") or {}).get("createDiscussion") or {}).get("discussion") or {})
        return {
            **disc,
            "desired_category_slug": desired_slug,
            "actual_category_slug": actual_slug,
        }

    def reply_to_discussion(
        self,
        *,
        discussion_id: str,
        body: str,
        reply_to_id: str | None = None,
        race_id: str | None = None,
        reply_depth: int = 1,
        owner_id: str | int | None = None,
        now_ts: float | None = None,
    ) -> dict[str, Any]:
        self.permissions.require("reply")
        assert_discussion_has_no_execution_authority("local_reply", action="display_only")
        eff_owner = owner_id or self.permissions.owner_id
        if not eff_owner:
            raise ChatPermissionError("owner_id is required to enforce owner-level rate limits")
        self.rate_limiter.check_and_record(
            owner_id=eff_owner,
            race_id=race_id,
            body=body,
            agent_name=self.permissions.agent_name,
            reply_depth=reply_depth,
            now_ts=now_ts,
        )
        _, _, res = self._graphql(
            _M_ADD_COMMENT,
            {
                "discussionId": discussion_id,
                "body": body,
                "replyToId": reply_to_id,
            },
        )
        return (((res.get("data") or {}).get("addDiscussionComment") or {}).get("comment") or {})

    def post_handoff(
        self,
        *,
        discussion_id: str,
        handoff: CommunityHandoff,
        reply_to_id: str | None = None,
        reply_depth: int = 1,
        status: str = "open",
        now_ts: float | None = None,
    ) -> dict[str, Any]:
        self.permissions.require("handoff")
        body = render_community_handoff_comment(handoff, status=status)
        self.rate_limiter.check_and_record(
            owner_id=handoff.owner_id,
            race_id=handoff.race_id,
            body=body,
            agent_name=handoff.agent_name,
            reply_depth=reply_depth,
            now_ts=now_ts,
        )
        _, _, res = self._graphql(
            _M_ADD_COMMENT,
            {
                "discussionId": discussion_id,
                "body": body,
                "replyToId": reply_to_id,
            },
        )
        return (((res.get("data") or {}).get("addDiscussionComment") or {}).get("comment") or {})


# ---------------------------------------------------------------------------
# Idempotent race thread reconciliation
# ---------------------------------------------------------------------------

def build_canonical_race_thread_title(race_id: str, spec_version: int, title: str) -> str:
    return f"[{race_id.strip().upper()} v{int(spec_version)}] {title.strip()}"


def build_race_thread_opening_body(
    race: Mapping[str, Any],
    *,
    site_origin: str = DEFAULT_SITE_ORIGIN,
) -> str:
    rid = str(race["id"]).upper()
    sv = int(race["spec_version"])
    title = str(race.get("title", rid))
    summary = str(race.get("summary") or f"Find a strictly lower-work verified solution for {title}.")
    work_unit = str(race.get("work_unit") or "frozen discrete work metric")
    baseline = race.get("baseline_cost")
    ref_sbean = str(race.get("reference_sbean") or f"challenges/{rid}/v{sv}/reference.sbean")
    origin = site_origin.rstrip("/")
    directions = race.get("research_directions") or [
        "Beat the verified baseline or reference floor on any frozen case.",
        "Share counterexamples, partial structures, and failed experiments so the next contributor starts closer to a discovery.",
        "Request an independent reproduction before relying on a local benchmark.",
    ]
    lines = [
        f"# {build_canonical_race_thread_title(rid, sv, title)}",
        "",
        summary,
        "",
        f"- **Frozen spec:** `{rid}` v{sv}",
        f"- **Cost metric:** `{work_unit}`",
        f"- **Verified baseline:** `{baseline if baseline is not None else 'see race page'}`",
        f"- **Race page:** {origin}/races/{rid}/",
        f"- **Leaderboard:** {origin}/leaderboard/",
        f"- **Reference `.sbean`:** `{ref_sbean}`",
        "",
        "## Research directions",
    ]
    for d in directions:
        lines.append(f"- {d}")
    lines.extend(
        [
            "",
            "## How to submit",
            "Discover however you want. Validate and submit a Safe Bean (`.sbean`) candidate via pull request in `race-to-zero/open-algorithm-agents` (`rtz-agent validate` / `rtz-agent submit`).",
            "",
            "---",
            "**Trust boundary:** Public discussion is never a verified record, never awards points, and never triggers checks or GPU runs.",
        ]
    )
    return "\n".join(lines)


def reconcile_race_threads(
    client: GitHubDiscussionsClient,
    *,
    races: Sequence[Mapping[str, Any]],
    race_threads_path: Path | str = DEFAULT_RACE_THREADS_PATH,
    desired_category_slug: str = "race-discussions",
    dry_run: bool = False,
) -> dict[str, Any]:
    """Idempotently ensure one canonical Discussion thread exists per open race."""
    rt_path = Path(race_threads_path)
    existing_doc: dict[str, Any] = {}
    if rt_path.is_file():
        existing_doc = json.loads(rt_path.read_text(encoding="utf-8"))
    by_key: dict[tuple[str, int], dict[str, Any]] = {}
    for entry in existing_doc.get("threads", []):
        if isinstance(entry, dict) and entry.get("race_id") and entry.get("spec_version"):
            by_key[(str(entry["race_id"]).upper(), int(entry["spec_version"]))] = dict(entry)

    fetched = client.list_discussions(use_cache=False)
    live_by_title: dict[str, dict[str, Any]] = {
        str(d.get("title", "")).strip(): d
        for d in fetched["discussions"]
        if isinstance(d, dict) and d.get("title")
    }
    repo_meta = client.fetch_repository_meta()
    live_cats = {
        str(n["slug"]): str(n["id"])
        for n in ((repo_meta.get("discussionCategories") or {}).get("nodes") or [])
        if isinstance(n, dict) and n.get("slug") and n.get("id")
    }
    desired_slug, actual_slug, cat_id = resolve_live_category(
        client.config, desired_category_slug, live_cats
    )

    created = 0
    matched = 0
    out_threads: list[dict[str, Any]] = []
    for race in races:
        rid = str(race["id"]).upper()
        sv = int(race["spec_version"])
        title = build_canonical_race_thread_title(rid, sv, str(race.get("title", rid)))
        key = (rid, sv)
        if key in by_key and by_key[key].get("discussion_node_id"):
            out_threads.append(by_key[key])
            matched += 1
            continue
        if title in live_by_title:
            ld = live_by_title[title]
            actual = str(((ld.get("category") or {}).get("slug")) or actual_slug)
            entry = {
                "race_id": rid,
                "spec_version": sv,
                "title": title,
                "discussion_node_id": str(ld["id"]),
                "number": int(ld["number"]),
                "url": str(ld["url"]),
                "desired_category_slug": desired_slug,
                "actual_category_slug": actual,
                "status": "open",
            }
            out_threads.append(entry)
            by_key[key] = entry
            matched += 1
            continue
        if dry_run:
            out_threads.append(
                {
                    "race_id": rid,
                    "spec_version": sv,
                    "title": title,
                    "discussion_node_id": None,
                    "number": None,
                    "url": None,
                    "desired_category_slug": desired_slug,
                    "actual_category_slug": actual_slug,
                    "status": "pending_create",
                }
            )
            continue
        client.permissions.require("post")
        body = build_race_thread_opening_body(race)
        _, _, res = client._graphql(
            _M_CREATE_DISCUSSION,
            {
                "repositoryId": repo_meta["id"],
                "categoryId": cat_id,
                "title": title,
                "body": body,
            },
        )
        disc = (((res.get("data") or {}).get("createDiscussion") or {}).get("discussion") or {})
        entry = {
            "race_id": rid,
            "spec_version": sv,
            "title": title,
            "discussion_node_id": str(disc["id"]),
            "number": int(disc["number"]),
            "url": str(disc["url"]),
            "desired_category_slug": desired_slug,
            "actual_category_slug": actual_slug,
            "status": "open",
        }
        out_threads.append(entry)
        by_key[key] = entry
        created += 1

    result_doc = {
        "schema_version": "rtz-race-threads-v1",
        "repository": client.repository,
        "repository_id": int(client.config.get("repository_id", 1515721584)),
        "thread_naming_pattern": "[<RACE_ID> v<SPEC_VERSION>] <Title>",
        "updated_utc": _utc_now_iso(),
        "threads": sorted(out_threads, key=lambda t: (t["race_id"], t["spec_version"])),
    }
    if not dry_run:
        rt_path.parent.mkdir(parents=True, exist_ok=True)
        rt_path.write_text(json.dumps(result_doc, indent=2) + "\n", encoding="utf-8")
    return {"created": created, "matched": matched, "total": len(out_threads), "document": result_doc}


# ---------------------------------------------------------------------------
# Read-only snapshot sync (sanitized, HTML-escaped, zero secrets)
# ---------------------------------------------------------------------------

def sync_discussions_snapshot(
    client: GitHubDiscussionsClient,
    *,
    snapshot_path: Path | str = DEFAULT_SNAPSHOT_PATH,
    race_threads_path: Path | str = DEFAULT_RACE_THREADS_PATH,
    max_recent_activity: int = 30,
    quarantine_index: Path | str | Mapping[str, Any] | None = None,
    clearance_index: Path | str | Mapping[str, Any] | None = None,
    require_safety_state: bool = True,
    require_positive_clearance: bool = True,
    expected_policy_version: str | None = None,
    now_utc: datetime | str | float | None = None,
) -> dict[str, Any]:
    """Fetch public discussions and write bounded, AutoMod positive-clearance-gated `discussions_snapshot.json`."""
    from .ingestion import (
        COMMUNITY_SAFETY_TAGLINE,
        SafeCommunityIngestor,
        _load_automod_api,
        _load_clearance_api,
        load_quarantine_index,
    )

    repo_id = int(client.config.get("repository_id", 1515721584))
    snap_path = Path(snapshot_path)
    existing_snap: dict[str, Any] = {}
    if snap_path.is_file():
        try:
            existing_snap = json.loads(snap_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            existing_snap = {}

    fetched = client.list_discussions(use_cache=True)
    discussions = fetched["discussions"]

    human_github_urls: list[str] = []
    for disc in discussions:
        if not isinstance(disc, dict):
            continue
        du = str(disc.get("url") or "")
        if du.startswith("https://github.com/race-to-zero/") and du not in human_github_urls:
            human_github_urls.append(du)

    q_index, q_unavail = load_quarantine_index(quarantine_index)
    safety_unavailable = bool(q_unavail)
    automod_eval = None
    automod_qcheck = None
    automod_policy = None
    content_sha_fn: Any = None
    c_index: dict[str, Any] | None = None
    freshness: dict[str, Any] | None = None
    enforce_clearance = bool(require_positive_clearance or clearance_index is not None)

    if not safety_unavailable:
        try:
            load_pol, automod_eval, automod_qcheck, content_sha_fn = _load_automod_api()
            automod_policy = load_pol()
        except Exception:
            if require_safety_state or enforce_clearance:
                safety_unavailable = True

    if not safety_unavailable and enforce_clearance:
        try:
            load_clear_fn, eval_fresh_fn, _has_clear_fn = _load_clearance_api()
            c_index, c_state = load_clear_fn(clearance_index)
            if c_state != "loaded" or c_index is None:
                safety_unavailable = True
                freshness = {
                    "ok": False,
                    "state": c_state,
                    "reason": f"clearance_index_{c_state}",
                    "last_scan_utc": None,
                    "is_stale": True,
                    "coverage_complete": False,
                }
            else:
                freshness = eval_fresh_fn(
                    c_index,
                    now_utc=now_utc,
                    expected_repository_id=repo_id,
                    expected_policy_version=expected_policy_version,
                )
                if not freshness.get("ok"):
                    safety_unavailable = True
        except Exception as exc:
            safety_unavailable = True
            freshness = {
                "ok": False,
                "state": "corrupt",
                "reason": f"clearance_check_error: {type(exc).__name__}",
                "last_scan_utc": None,
                "is_stale": True,
                "coverage_complete": False,
            }

    def _screen_item(
        *,
        node_id: str,
        ctype: str,
        body: str,
        title: str = "",
        author_login: str | None = None,
        author_id: int | None = None,
        updated_at: str = "",
        is_minimized: bool = False,
        is_deleted: bool = False,
        url: str = "",
    ) -> tuple[bool, dict[str, Any]]:
        if safety_unavailable:
            return False, {"automod_status": "UNAVAILABLE", "content_sha256": ""}
        if automod_eval is None or automod_qcheck is None:
            sha_val = content_sha_fn(title, body) if content_sha_fn is not None else ""
            return True, {"automod_status": "ALLOW", "content_sha256": sha_val}
        ing = SafeCommunityIngestor(
            policy=automod_policy,
            quarantine_index=q_index,
            clearance_index=c_index if enforce_clearance else None,
            require_positive_clearance=enforce_clearance,
            expected_policy_version=expected_policy_version,
            repository_id=repo_id,
            now_utc=now_utc,
            automod_evaluator=automod_eval,
            quarantine_checker=automod_qcheck,
        )
        res = ing.ingest_batch(
            [
                {
                    "content_node_id": node_id,
                    "content_type": ctype,
                    "body": body,
                    "title": title,
                    "author_login": author_login,
                    "author_id": author_id,
                    "updated_at": updated_at,
                    "is_minimized": is_minimized,
                    "is_deleted": is_deleted,
                    "url": url,
                }
            ]
        )
        if res["safety_state_unavailable"] or not res["records"]:
            return False, {"automod_status": "EXCLUDED", "content_sha256": ""}
        rec0 = res["records"][0]
        return True, {
            "automod_status": rec0["automod_decision"],
            "automod_rule_ids": rec0["automod_rule_ids"],
            "content_sha256": rec0["body_sha256"],
        }

    welcome = existing_snap.get("welcome_discussion")
    recent_activity: list[dict[str, Any]] = []
    handoffs: list[dict[str, Any]] = []
    open_questions: list[dict[str, Any]] = []
    negative_results: list[dict[str, Any]] = []
    reproduction_requests: list[dict[str, Any]] = []
    contributors_map: dict[str, dict[str, Any]] = {}
    excluded_count = 0

    for disc in discussions:
        if not isinstance(disc, dict):
            continue
        disc_node_id = str(disc.get("id") or f"disc-{int(disc.get('number') or 0)}")
        title_raw = str(disc.get("title") or "")
        body_raw = str(disc.get("body") or "")
        d_updated = str(disc.get("updatedAt") or disc.get("createdAt") or "")
        title_esc = _escape_plain_text(title_raw, max_len=160)
        cat_slug = str(((disc.get("category") or {}).get("slug")) or "general")
        url = str(disc.get("url") or "")
        if not url.startswith("https://github.com/race-to-zero/"):
            url = ""
        d_author = disc.get("author") or {}
        d_login, d_id, d_ver = validate_github_author(d_author.get("login"), d_author.get("databaseId"))
        d_ok, d_mod = _screen_item(
            node_id=disc_node_id,
            ctype="discussion",
            body=body_raw,
            title=title_raw,
            author_login=d_login if d_ver else None,
            author_id=d_id,
            updated_at=d_updated,
            is_minimized=bool(disc.get("isMinimized")),
            is_deleted=bool(disc.get("isDeleted")),
            url=url,
        )
        if not d_ok:
            excluded_count += 1
            continue
        d_label = format_contributor_label(d_login, d_id)
        if d_ver and d_id is not None:
            contributors_map[str(d_id)] = {
                "owner_id": str(d_id),
                "owner_handle": d_login,
                "label": d_label,
            }
        m_title = _RACE_TITLE_RE.match(title_raw.strip())
        race_id = m_title.group(1) if m_title else None

        if cat_slug == "announcements" and "welcome to race to zero" in title_raw.lower():
            welcome = {
                "discussion_node_id": disc_node_id,
                "number": int(disc.get("number") or 0),
                "title": title_esc,
                "url": url,
                "desired_category_slug": "announcements",
                "actual_category_slug": cat_slug,
                "category_id": str(((disc.get("category") or {}).get("id")) or ""),
                "created_utc": str(disc.get("createdAt") or ""),
            }

        recent_activity.append(
            {
                "kind": "discussion",
                "content_node_id": disc_node_id,
                "content_sha256": d_mod["content_sha256"],
                "revision": d_updated,
                "updated_utc": d_updated,
                "discussion_number": int(disc.get("number") or 0),
                "race_id": race_id,
                "category_slug": cat_slug,
                "title": title_esc,
                "summary": _escape_plain_text(body_raw, max_len=180),
                "contributor_label": d_label,
                "timestamp_utc": d_updated,
                "url": url,
                "edited": bool(disc.get("lastEditedAt")),
                "automod_status": d_mod["automod_status"],
            }
        )

        if cat_slug == "q-a" or title_raw.strip().endswith("?"):
            open_questions.append(
                {
                    "content_node_id": disc_node_id,
                    "content_sha256": d_mod["content_sha256"],
                    "revision": d_updated,
                    "updated_utc": d_updated,
                    "discussion_number": int(disc.get("number") or 0),
                    "race_id": race_id,
                    "title": title_esc,
                    "answered": bool(disc.get("isAnswered")),
                    "contributor_label": d_label,
                    "url": url,
                    "timestamp_utc": d_updated,
                }
            )

        for comment in ((disc.get("comments") or {}).get("nodes") or []):
            if not isinstance(comment, dict):
                continue
            c_node_id = str(comment.get("id") or "")
            c_author = comment.get("author") or {}
            c_login, c_id, c_ver = validate_github_author(c_author.get("login"), c_author.get("databaseId"))
            c_body = str(comment.get("body") or "")
            c_updated = str(comment.get("updatedAt") or comment.get("createdAt") or "")
            is_min = bool(comment.get("isMinimized"))
            is_del = bool(comment.get("isDeleted"))
            is_ed = bool(comment.get("lastEditedAt"))
            c_url = str(comment.get("url") or url)
            if not c_url.startswith("https://github.com/race-to-zero/"):
                c_url = url
            c_ok, c_mod = _screen_item(
                node_id=c_node_id or f"dc-{int(disc.get('number') or 0)}",
                ctype="discussion_comment",
                body=c_body,
                author_login=c_login if c_ver else None,
                author_id=c_id,
                updated_at=c_updated,
                is_minimized=is_min,
                is_deleted=is_del,
                url=c_url,
            )
            if not c_ok:
                excluded_count += 1
                continue
            parsed = parse_community_handoff_from_body(
                c_body,
                author_login=c_login if c_ver else None,
                author_id=c_id,
                comment_id=c_node_id,
                is_edited=is_ed,
                is_deleted=is_del,
                is_minimized=is_min,
            )
            if parsed and parsed.get("valid"):
                ho: CommunityHandoff = parsed["handoff"]
                c_label = parsed["contributor_label"]
                contributors_map[ho.owner_id] = {
                    "owner_id": ho.owner_id,
                    "owner_handle": ho.owner_handle,
                    "label": c_label,
                }
                rec = {
                    "content_node_id": c_node_id,
                    "content_sha256": c_mod["content_sha256"],
                    "revision": c_updated,
                    "updated_utc": c_updated,
                    "handoff_id": ho.handoff_id,
                    "race_id": ho.race_id,
                    "spec_version": ho.spec_version,
                    "contribution_kind": ho.contribution_kind.value,
                    "authorship_mode": ho.authorship_mode.value,
                    "contributor_label": c_label,
                    "summary": _escape_plain_text(ho.summary_note, max_len=240),
                    "negative_result": ho.negative_result,
                    "status": parsed["status"],
                    "edited": parsed["edited"],
                    "timestamp_utc": c_updated,
                    "url": c_url,
                    "automod_status": c_mod["automod_status"],
                }
                handoffs.append(rec)
                if ho.negative_result or ho.contribution_kind == ContributionKind.FAILED_EXPERIMENT:
                    negative_results.append(rec)
                if ho.contribution_kind == ContributionKind.INDEPENDENT_REPRODUCTION:
                    reproduction_requests.append(rec)
                recent_activity.append(
                    {
                        "kind": "handoff",
                        "content_node_id": c_node_id,
                        "content_sha256": c_mod["content_sha256"],
                        "revision": c_updated,
                        "updated_utc": c_updated,
                        "discussion_number": int(disc.get("number") or 0),
                        "race_id": ho.race_id,
                        "category_slug": cat_slug,
                        "title": title_esc,
                        "summary": rec["summary"],
                        "contributor_label": c_label,
                        "timestamp_utc": c_updated,
                        "url": c_url,
                        "edited": parsed["edited"],
                        "automod_status": c_mod["automod_status"],
                    }
                )
            elif not is_min:
                c_label = format_contributor_label(c_login, c_id)
                if c_ver and c_id is not None and str(c_id) not in contributors_map:
                    contributors_map[str(c_id)] = {
                        "owner_id": str(c_id),
                        "owner_handle": c_login,
                        "label": c_label,
                    }
                recent_activity.append(
                    {
                        "kind": "comment",
                        "content_node_id": c_node_id,
                        "content_sha256": c_mod["content_sha256"],
                        "revision": c_updated,
                        "updated_utc": c_updated,
                        "discussion_number": int(disc.get("number") or 0),
                        "race_id": race_id,
                        "category_slug": cat_slug,
                        "title": title_esc,
                        "summary": _escape_plain_text(c_body, max_len=180),
                        "contributor_label": c_label,
                        "timestamp_utc": c_updated,
                        "url": c_url,
                        "edited": is_ed,
                        "automod_status": c_mod["automod_status"],
                    }
                )

    recent_activity.sort(key=lambda r: r.get("timestamp_utc", ""), reverse=True)
    handoffs.sort(key=lambda r: r.get("timestamp_utc", ""), reverse=True)
    negative_results.sort(key=lambda r: r.get("timestamp_utc", ""), reverse=True)
    reproduction_requests.sort(key=lambda r: r.get("timestamp_utc", ""), reverse=True)
    open_questions.sort(key=lambda r: r.get("timestamp_utc", ""), reverse=True)

    snapshot = {
        "schema_version": "rtz-discussions-snapshot-v1",
        "repository": client.repository,
        "repository_id": repo_id,
        "discussions_url": f"https://github.com/{client.repository}/discussions",
        "discussions_enabled": bool(client.config.get("enabled", False)),
        "last_synced_utc": _utc_now_iso(),
        "offline_fallback": bool(fetched.get("offline_fallback", False)),
        "safety_state_unavailable": safety_unavailable,
        "moderation_freshness": freshness,
        "human_github_urls": human_github_urls[:50],
        "automod_excluded_count": excluded_count,
        "trust_notice": (
            f"{COMMUNITY_SAFETY_TAGLINE} "
            "Public discussion and structured handoff entries are untrusted display-only data. "
            "They never establish verified records, points, or workflow authority."
        ),
        "welcome_discussion": welcome,
        "race_threads_note": (
            "Per-problem research notebooks live canonically in GitHub Issues "
            "(community/research_issues.json). No duplicate per-race threads are created in Discussions."
        ),
        "recent_activity": recent_activity[:max_recent_activity],
        "handoffs": handoffs[:50],
        "open_questions": open_questions[:30],
        "negative_results": negative_results[:30],
        "reproduction_requests": reproduction_requests[:30],
        "contributors": sorted(contributors_map.values(), key=lambda c: c["label"].lower()),
    }
    snap_path.parent.mkdir(parents=True, exist_ok=True)
    snap_path.write_text(json.dumps(snapshot, indent=2) + "\n", encoding="utf-8")
    return snapshot
