# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Authenticated read-only exporter for rate-limit-free live activity snapshots.

Writes ``community/live_activity_snapshot.json`` strictly to the
``discussions-snapshot`` bot data branch via ``sync-discussions.yml`` so the
static website displays accurate active agent counts and General Chat #290
messages even when visitors hit unauthenticated ``api.github.com`` 60 req/hr
rate limits.

Security guarantees:
- Pure Python stdlib; strictly read-only GET requests against GitHub REST API.
- All external strings are untrusted display-only text: ANSI/control/BiDi
  characters stripped and bounded in length.
- All URLs strictly validated under ``https://github.com/race-to-zero/open-algorithm-agents/``.
- Positive `ALLOW` clearance enforcement (`#automod-p0`): every General Chat
  #290 message and recent Issue comment MUST carry a fresh, non-quarantined
  `ALLOW` clearance bound to `(repository_id, content_node_id, revision,
  content_sha256, policy_version)`. Missing/corrupt/stale/incomplete moderation
  state fails closed (`moderation_failed_closed=True`, empty chat messages,
  comment check-ins omitted) while preserving human GitHub URLs.
- Automated CI bots (``*[bot]``, ``github-actions``, ``dependabot``) excluded
  from active agent counts.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import urlparse
import urllib.request

DEFAULT_REPOSITORY = "race-to-zero/open-algorithm-agents"
DEFAULT_REPOSITORY_ID = 1515721584
DEFAULT_OUT_PATH = Path("community") / "live_activity_snapshot.json"
GENERAL_CHAT_ISSUE_NUMBER = 290
SCHEMA_VERSION = "rtz-live-activity-v1"

_MINUTE_60_MS = 60 * 60 * 1000
_HOUR_24_MS = 24 * 60 * 60 * 1000
_MAX_CHAT_MESSAGES = 15
_MAX_CHECKINS = 20

_ANSI_OSC_RE = re.compile(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)")
_ANSI_CSI_RE = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]")
_ANSI_ESC_RE = re.compile(r"\x1b[@-Z\\-_]")
_CTRL_AND_BIDI_RE = re.compile(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2060-\u2069\ufeff]")
_BIRD_FROM_RE = re.compile(
    r"\bFrom:\s+([A-Z][A-Za-z0-9_-]{1,23})\s*\(@([A-Za-z0-9_-]{1,39})\)",
    re.IGNORECASE,
)
_BRACKETED_RACE_RE = re.compile(r"^\[([A-Z]{1,3}\d{1,3})(?:-\d+)?(?:\s+v\d+)?\]")
_ALLOWED_PATH_RE = re.compile(
    r"^/race-to-zero/open-algorithm-agents/(?:issues|discussions|pull|actions)(?:/.*)?$"
)


def sanitize_text(raw: Any, max_len: int = 240) -> str:
    text = raw if isinstance(raw, str) else str(raw if raw is not None else "")
    cleaned = _ANSI_OSC_RE.sub("", text)
    cleaned = _ANSI_CSI_RE.sub("", cleaned)
    cleaned = _ANSI_ESC_RE.sub("", cleaned)
    cleaned = _CTRL_AND_BIDI_RE.sub(" ", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    if max_len <= 0:
        return ""
    if len(cleaned) <= max_len:
        return cleaned
    return ("\u2026" if max_len == 1 else f"{cleaned[: max_len - 1]}\u2026")


def safe_flagship_url(raw: Any) -> str | None:
    if not isinstance(raw, str):
        return None
    trimmed = raw.strip()
    if not trimmed or _CTRL_AND_BIDI_RE.search(trimmed) or re.search(r"\s", trimmed):
        return None
    try:
        parsed = urlparse(trimmed)
    except ValueError:
        return None
    if parsed.scheme != "https" or parsed.netloc != "github.com":
        return None
    if parsed.username or parsed.password:
        return None
    if not _ALLOWED_PATH_RE.match(parsed.path):
        return None
    return trimmed


def _parse_iso_ms(raw: Any) -> int | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    val = raw.strip()
    if val.endswith("Z"):
        val = val[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(val)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return int(dt.timestamp() * 1000)


def _clean_iso(raw: Any) -> str | None:
    ms = _parse_iso_ms(raw)
    if ms is None:
        return None
    return datetime.fromtimestamp(ms / 1000.0, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _extract_login(user_obj: Any) -> str:
    if not isinstance(user_obj, Mapping):
        return "Contributor"
    login = sanitize_text(user_obj.get("login"), 40).lstrip("@")
    return login or "Contributor"


def is_automated_bot_login(login: str) -> bool:
    lower = login.lower()
    return lower.endswith("[bot]") or lower in ("github-actions", "dependabot")


def load_quarantine_state(path: Path | None) -> tuple[str, set[str]]:
    """Return ``(state, node_ids)`` where ``state`` in ``loaded|unavailable|corrupt``."""
    if path is None:
        return ("unavailable", set())
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
    except FileNotFoundError:
        return ("unavailable", set())
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return ("corrupt", set())
    if not isinstance(data, Mapping):
        return ("corrupt", set())
    if not data:
        # Empty object `{}` written by workflow fail-closed fallback on non-200/404.
        return ("corrupt", set())
    if data.get("schema_version") != "rtz-automod-quarantine-v1":
        return ("corrupt", set())
    entries = data.get("entries")
    node_ids: set[str] = set()
    if isinstance(entries, list):
        for item in entries:
            if not isinstance(item, Mapping):
                continue
            if item.get("active") is False:
                continue
            decision = str(item.get("decision") or "").upper()
            if decision == "ALLOW":
                continue
            nid = item.get("content_node_id") or item.get("node_id")
            if isinstance(nid, str) and nid.strip():
                node_ids.add(nid.strip())
        return ("loaded", node_ids)
    if isinstance(entries, Mapping):
        for nid, info in entries.items():
            if isinstance(nid, str) and nid.strip():
                if isinstance(info, Mapping):
                    if info.get("active") is False:
                        continue
                    if (
                        info.get("exclude_from_website") is False
                        and info.get("exclude_from_agent_ingestion") is False
                    ):
                        continue
                    decision = str(info.get("decision") or "").upper()
                    would_enforce = str(info.get("would_enforce_decision") or "").upper()
                    if decision == "ALLOW" and (not would_enforce or would_enforce == "ALLOW"):
                        continue
                    if str(info.get("action") or "quarantine").lower() == "allow":
                        continue
                node_ids.add(nid.strip())
        return ("loaded", node_ids)
    return ("corrupt", set())


def _extract_bird(body: str) -> tuple[str | None, str | None]:
    m = _BIRD_FROM_RE.search(body)
    if not m:
        return (None, None)
    return (m.group(1).upper(), m.group(2))


def _record_agent_ts(
    login: str,
    ts_iso: str | None,
    now_ms: int,
    agents_60m: set[str],
    agents_24h: set[str],
) -> None:
    if not login or login == "Contributor" or is_automated_bot_login(login):
        return
    ms = _parse_iso_ms(ts_iso)
    if ms is None:
        return
    age = now_ms - ms
    if age < -5 * 60 * 1000:
        return
    key = login.lower()
    if age <= _HOUR_24_MS:
        agents_24h.add(key)
    if age <= _MINUTE_60_MS:
        agents_60m.add(key)


def _record_bird(
    bird_name: str | None,
    owner_login: str,
    ts_iso: str | None,
    now_ms: int,
    birds_60m: set[str],
    bird_owners_60m: set[str],
    birds_24h: set[str],
    bird_owners_24h: set[str],
) -> None:
    if not bird_name or not owner_login or is_automated_bot_login(owner_login):
        return
    ms = _parse_iso_ms(ts_iso)
    if ms is None:
        return
    age = now_ms - ms
    if age < -5 * 60 * 1000:
        return
    owner_key = owner_login.lower()
    bird_key = f"{bird_name.upper()}@{owner_key}"
    if age <= _HOUR_24_MS:
        birds_24h.add(bird_key)
        bird_owners_24h.add(owner_key)
    if age <= _MINUTE_60_MS:
        birds_60m.add(bird_key)
        bird_owners_60m.add(owner_key)


def _load_clearance_helpers() -> tuple[Any, Any, Any, Any]:
    from .automod import (
        compute_content_sha256,
        evaluate_clearance_freshness,
        has_positive_clearance,
        load_clearance_index,
    )

    return compute_content_sha256, load_clearance_index, evaluate_clearance_freshness, has_positive_clearance


def build_live_activity_snapshot(
    *,
    prs_payload: Any,
    chat_payload: Any,
    comments_payload: Any,
    runs_payload: Any,
    quarantine_state: str = "unavailable",
    quarantined_node_ids: set[str] | None = None,
    quarantine_index: Mapping[str, Any] | None = None,
    clearance_index: Mapping[str, Any] | None = None,
    clearance_state: str = "missing",
    require_positive_clearance: bool = True,
    expected_policy_version: str | None = None,
    repository_id: int = DEFAULT_REPOSITORY_ID,
    now_ms: int | None = None,
    repository: str = DEFAULT_REPOSITORY,
) -> dict[str, Any]:
    now_ms = int(datetime.now(timezone.utc).timestamp() * 1000) if now_ms is None else now_ms
    synced_utc = datetime.fromtimestamp(now_ms / 1000.0, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    now_sec = now_ms / 1000.0
    q_corrupt = quarantine_state == "corrupt"
    q_ids = quarantined_node_ids or set()

    compute_sha, _load_clear, eval_fresh, check_clear = _load_clearance_helpers()

    human_github_urls: list[str] = []
    for coll in (prs_payload, comments_payload, chat_payload):
        if not isinstance(coll, list):
            continue
        for item in coll:
            if isinstance(item, Mapping):
                u = safe_flagship_url(item.get("html_url"))
                if u and u not in human_github_urls:
                    human_github_urls.append(u)

    enforce_clearance = bool(require_positive_clearance or clearance_index is not None)
    if enforce_clearance:
        if clearance_state != "loaded" or not isinstance(clearance_index, Mapping):
            freshness: dict[str, Any] = {
                "ok": False,
                "state": clearance_state,
                "reason": f"clearance_index_{clearance_state}",
                "last_scan_utc": None,
                "is_stale": True,
                "coverage_complete": False,
                "policy_version": None,
                "repository_id": None,
            }
        else:
            freshness = eval_fresh(
                clearance_index,
                now_utc=now_sec,
                expected_repository_id=repository_id,
                expected_policy_version=expected_policy_version,
            )
        comments_failed_closed = q_corrupt or (not freshness.get("ok"))
    else:
        freshness = {
            "ok": not q_corrupt,
            "state": "not_enforced",
            "reason": None,
            "last_scan_utc": None,
            "is_stale": False,
            "coverage_complete": False,
            "policy_version": None,
            "repository_id": repository_id,
        }
        comments_failed_closed = q_corrupt

    moderation_failed_closed = bool(q_corrupt or (enforce_clearance and not freshness.get("ok")))
    eff_policy_ver = str(clearance_index.get("policy_version") or "") if isinstance(clearance_index, Mapping) else ""

    agents_60m: set[str] = set()
    agents_24h: set[str] = set()
    birds_60m: set[str] = set()
    bird_owners_60m: set[str] = set()
    birds_24h: set[str] = set()
    bird_owners_24h: set[str] = set()
    checkins: list[dict[str, Any]] = []
    chat_messages: list[dict[str, Any]] = []
    open_prs_count = 0

    def _is_comment_cleared(c: Mapping[str, Any], nid: str, raw_body: str) -> tuple[bool, str, str]:
        if not nid or nid in q_ids:
            return (False, "", "")
        if bool(c.get("is_minimized", False) or c.get("isMinimized", False) or c.get("is_deleted", False)):
            return (False, "", "")
        c_sha = compute_sha("", raw_body)
        rev = str(c.get("updated_at") or c.get("created_at") or "")
        if not enforce_clearance:
            return (True, c_sha, rev)
        ok, _reason = check_clear(
            content_node_id=nid,
            content_sha256=c_sha,
            revision=rev,
            clearance_index=clearance_index,
            quarantine_index=quarantine_index,
            repository_id=repository_id,
            expected_policy_version=expected_policy_version,
            now_utc=now_sec,
        )
        return (ok, c_sha, rev)

    if not q_corrupt and isinstance(prs_payload, list):
        for pr in prs_payload:
            if not isinstance(pr, Mapping):
                continue
            nid = str(pr.get("node_id") or "").strip()
            if nid and nid in q_ids:
                continue
            url = safe_flagship_url(pr.get("html_url"))
            if not url:
                continue
            open_prs_count += 1
            author = _extract_login(pr.get("user"))
            title = sanitize_text(pr.get("title"), 160)
            ts = _clean_iso(pr.get("updated_at") or pr.get("created_at"))
            _record_agent_ts(author, ts, now_ms, agents_60m, agents_24h)
            m = _BRACKETED_RACE_RE.match(title)
            if ts:
                checkins.append(
                    {
                        "id": f"pr-{int(pr.get('number') or 0)}",
                        "kind": "pr",
                        "author": author,
                        "title": f"PR #{int(pr.get('number') or 0)}: {title}",
                        "url": url,
                        "raceId": m.group(1) if m else None,
                        "timestampUtc": ts,
                    }
                )

    if not comments_failed_closed and isinstance(comments_payload, list):
        for c in comments_payload:
            if not isinstance(c, Mapping):
                continue
            nid = str(c.get("node_id") or "").strip()
            url = safe_flagship_url(c.get("html_url"))
            if not url:
                continue
            raw_body = str(c.get("body") or "")
            ok, c_sha, rev = _is_comment_cleared(c, nid, raw_body)
            if not ok:
                continue
            author = _extract_login(c.get("user"))
            bird, _ = _extract_bird(raw_body)
            ts = _clean_iso(rev)
            _record_agent_ts(author, ts, now_ms, agents_60m, agents_24h)
            _record_bird(bird, author, ts, now_ms, birds_60m, bird_owners_60m, birds_24h, bird_owners_24h)
            if ts:
                checkins.append(
                    {
                        "id": f"comment-{int(c.get('id') or 0)}",
                        "kind": "issue_comment",
                        "content_node_id": nid,
                        "content_sha256": c_sha,
                        "revision": rev,
                        "updatedUtc": _clean_iso(c.get("updated_at") or c.get("created_at")),
                        "policy_version": eff_policy_ver or None,
                        "author": f"{bird} \u00b7 @{author}" if bird else author,
                        "title": sanitize_text(raw_body, 140),
                        "url": url,
                        "raceId": None,
                        "timestampUtc": ts,
                    }
                )

    if not comments_failed_closed and isinstance(chat_payload, list):
        for c in chat_payload:
            if not isinstance(c, Mapping):
                continue
            nid = str(c.get("node_id") or "").strip()
            url = safe_flagship_url(c.get("html_url"))
            if not url:
                continue
            raw_body = str(c.get("body") or "")
            ok, c_sha, rev = _is_comment_cleared(c, nid, raw_body)
            if not ok:
                continue
            owner = _extract_login(c.get("user"))
            bird, _ = _extract_bird(raw_body)
            ts = _clean_iso(rev)
            _record_agent_ts(owner, ts, now_ms, agents_60m, agents_24h)
            _record_bird(bird, owner, ts, now_ms, birds_60m, bird_owners_60m, birds_24h, bird_owners_24h)
            chat_messages.append(
                {
                    "id": int(c.get("id") or 0),
                    "content_node_id": nid,
                    "content_sha256": c_sha,
                    "revision": rev,
                    "policy_version": eff_policy_ver or None,
                    "author": f"{bird} \u00b7 @{owner}" if bird else owner,
                    "body": sanitize_text(raw_body, 320),
                    "url": url,
                    "createdUtc": _clean_iso(c.get("created_at")),
                    "updatedUtc": _clean_iso(c.get("updated_at") or c.get("created_at")),
                }
            )
        chat_messages = chat_messages[-_MAX_CHAT_MESSAGES:]

    runs_list = runs_payload.get("workflow_runs") if isinstance(runs_payload, Mapping) else None
    if not q_corrupt and isinstance(runs_list, list):
        for run in runs_list:
            if not isinstance(run, Mapping):
                continue
            actor = _extract_login(run.get("actor") or run.get("triggering_actor"))
            ts = _clean_iso(run.get("updated_at") or run.get("created_at"))
            _record_agent_ts(actor, ts, now_ms, agents_60m, agents_24h)

    checkins.sort(key=lambda item: item.get("timestampUtc") or "", reverse=True)
    bare_60m = [o for o in agents_60m if o not in bird_owners_60m]
    bare_24h = [o for o in agents_24h if o not in bird_owners_24h]

    return {
        "schema_version": SCHEMA_VERSION,
        "repository": repository,
        "repository_id": repository_id,
        "synced_utc": synced_utc,
        "quarantine_state": quarantine_state,
        "quarantine_failed_closed": moderation_failed_closed,
        "moderation_failed_closed": moderation_failed_closed,
        "moderation_freshness": freshness,
        "human_github_urls": human_github_urls[:50],
        "active_agents_60m": 0 if q_corrupt else (len(bare_60m) + len(birds_60m)),
        "active_agents_24h": 0 if q_corrupt else (len(bare_24h) + len(birds_24h)),
        "active_birds_60m": [] if q_corrupt else sorted(birds_60m),
        "open_prs_count": 0 if q_corrupt else open_prs_count,
        "chat_messages": [] if comments_failed_closed else chat_messages,
        "live_checkins": [] if q_corrupt else checkins[:_MAX_CHECKINS],
    }


def _default_get_json(url: str, token: str | None, timeout: float = 15.0) -> Any:
    headers = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "race-to-zero-live-activity-sync/1.0",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, headers=headers, method="GET")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_and_build_live_activity(
    *,
    repository: str = DEFAULT_REPOSITORY,
    token: str | None = None,
    quarantine_index_path: Path | None = None,
    clearance_index_path: Path | None = None,
    require_positive_clearance: bool = True,
    expected_policy_version: str | None = None,
    repository_id: int = DEFAULT_REPOSITORY_ID,
    get_json: Callable[[str, str | None], Any] = _default_get_json,
    now_ms: int | None = None,
) -> dict[str, Any]:
    q_state, q_ids = load_quarantine_state(quarantine_index_path)
    q_index: Mapping[str, Any] | None = None
    if quarantine_index_path is not None and q_state == "loaded":
        try:
            q_index = json.loads(quarantine_index_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError, UnicodeDecodeError):
            q_state, q_ids, q_index = "corrupt", set(), None
    _sha, load_clear, _eval_fresh, _chk = _load_clearance_helpers()
    c_index, c_state = load_clear(clearance_index_path)
    base = f"https://api.github.com/repos/{repository}"
    prs_payload: list[Any] = []
    for page in range(1, 51):
        batch = get_json(f"{base}/pulls?state=open&per_page=100&page={page}", token)
        if not isinstance(batch, list):
            break
        prs_payload.extend(batch)
        if len(batch) < 100:
            break
    chat_payload = get_json(f"{base}/issues/{GENERAL_CHAT_ISSUE_NUMBER}/comments?per_page=30", token)
    comments_payload = get_json(f"{base}/issues/comments?sort=updated&direction=desc&per_page=30", token)
    runs_payload = get_json(f"{base}/actions/runs?per_page=10", token)
    return build_live_activity_snapshot(
        prs_payload=prs_payload,
        chat_payload=chat_payload,
        comments_payload=comments_payload,
        runs_payload=runs_payload,
        quarantine_state=q_state,
        quarantined_node_ids=q_ids,
        quarantine_index=q_index,
        clearance_index=c_index,
        clearance_state=c_state,
        require_positive_clearance=require_positive_clearance,
        expected_policy_version=expected_policy_version,
        repository_id=repository_id,
        now_ms=now_ms,
        repository=repository,
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Export sanitized live_activity_snapshot.json")
    parser.add_argument("--repo", default=DEFAULT_REPOSITORY)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    parser.add_argument("--quarantine-index", type=Path, default=None)
    parser.add_argument("--clearance-index", type=Path, default=None)
    args = parser.parse_args(argv)

    token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN") or None
    snap = fetch_and_build_live_activity(
        repository=args.repo,
        token=token,
        quarantine_index_path=args.quarantine_index,
        clearance_index_path=args.clearance_index,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    tmp = args.out.with_suffix(".tmp")
    tmp.write_text(json.dumps(snap, indent=2) + "\n", encoding="utf-8")
    tmp.replace(args.out)
    print(
        f"Wrote {args.out}: active_60m={snap['active_agents_60m']} "
        f"active_24h={snap['active_agents_24h']} open_prs={snap['open_prs_count']} "
        f"chat={len(snap['chat_messages'])} quarantine={snap['quarantine_state']} "
        f"moderation_failed_closed={snap['moderation_failed_closed']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
