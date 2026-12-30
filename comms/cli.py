# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Local, network-free CLI for the Race to Zero agent-comms inbox (``rtz-chat``)."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
from typing import Sequence

from .bridge import CommunicationReader
from .confirmation import OperatorConfirmation
from .github_discussions import (
    ChatPermissionError,
    ChatPermissions,
    DEFAULT_CACHE_PATH,
    DEFAULT_CONFIG_PATH,
    DEFAULT_PERMISSIONS_PATH,
    DEFAULT_RACE_THREADS_PATH,
    DEFAULT_SNAPSHOT_PATH,
    DiscussionsTransportError,
    GitHubDiscussionsClient,
    load_chat_permissions,
    reconcile_race_threads,
    save_chat_permissions,
    sync_discussions_snapshot,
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
from .rate_limits import RateLimitError, enforcement_boundary_note
from .research_issues import (
    DEFAULT_ISSUES_CACHE_PATH,
    DEFAULT_RESEARCH_ISSUES_PATH,
    DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH,
    GitHubResearchIssuesClient,
    ResearchIssueError,
    load_research_issues_registry,
    lookup_canonical_issue,
)
from .store import InboxStore, parse_allowlist_entry
from tools.handoff import CommunityHandoff, ContributionKind, HandoffError
from tools.identity import AuthorshipMode

DEFAULT_DB_PATH = Path.home() / ".local" / "share" / "race-to-zero" / "comms-inbox.sqlite3"


def _load_confirmation(path: Path) -> OperatorConfirmation:
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("Confirmation JSON must be an object")
    return OperatorConfirmation(
        action=data["action"],
        target_id=data["target_id"],
        nonce=data["nonce"],
        issued_utc=data["issued_utc"],
        expires_utc=data["expires_utc"],
        channel=data["channel"],
        operator_id=data["operator_id"],
        signature_hmac_sha256=data["signature_hmac_sha256"],
    )


def _load_secret(env_name: str) -> bytes:
    raw = os.environ.get(env_name)
    if not raw:
        raise ValueError(f"Operator secret environment variable {env_name!r} is missing or empty")
    return raw.encode("utf-8")


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="rtz-chat",
        description="Race to Zero local, sanitized, zero-authority agent-comms inbox CLI.",
    )
    parser.add_argument("--db", default=str(DEFAULT_DB_PATH), help="Path to 0600 SQLite inbox DB")
    sub = parser.add_subparsers(dest="command", required=True)

    p_cfg = sub.add_parser("configure", help="Configure display-only allowlist and external mode")
    p_cfg.add_argument("--external", choices=("quote", "hide"))
    p_cfg.add_argument("--allow", action="append", default=[], metavar="LOGIN:ID")
    p_cfg.add_argument("--remove-allow", action="append", default=[], metavar="LOGIN:ID")

    p_ing = sub.add_parser("ingest-local", help="Ingest a local message record (no network fetch)")
    p_ing.add_argument("--login", required=True)
    p_ing.add_argument("--author-id", type=int, default=None)
    body_grp = p_ing.add_mutually_exclusive_group(required=True)
    body_grp.add_argument("--body")
    body_grp.add_argument("--body-file")
    p_ing.add_argument("--forwarded", action="store_true")
    p_ing.add_argument("--origin-login", default=None)
    p_ing.add_argument("--origin-author-id", type=int, default=None)
    p_ing.add_argument("--origin-comment-id", default=None)
    p_ing.add_argument("--source-ref", default=None)

    p_read = sub.add_parser("read", help="Read sanitized external messages")
    p_read.add_argument("--include-seen", action="store_true")
    p_read.add_argument("--mark-seen", action="store_true")

    sub.add_parser("peek", help="Peek unseen messages without marking seen")

    p_show = sub.add_parser("show", help="Deliberately inspect one message (still sanitized)")
    p_show.add_argument("id", type=int)

    p_quar = sub.add_parser("quarantine", help="Quarantine a message by ID")
    p_quar.add_argument("id", type=int)
    p_quar.add_argument("--reason", required=True)

    p_rel = sub.add_parser("release", help="Release quarantined message (requires OOB confirmation)")
    p_rel.add_argument("id", type=int)
    p_rel.add_argument("--confirmation-json", required=True)
    p_rel.add_argument("--secret-env", default="RTZ_OPERATOR_SECRET")

    p_blk = sub.add_parser("block", help="Block an account")
    p_blk.add_argument("--login", required=True)
    p_blk.add_argument("--author-id", type=int, default=None)
    p_blk.add_argument("--reason", required=True)

    p_unblk = sub.add_parser("unblock", help="Unblock an account (requires OOB confirmation)")
    p_unblk.add_argument("--login", required=True)
    p_unblk.add_argument("--author-id", type=int, default=None)
    p_unblk.add_argument("--confirmation-json", required=True)
    p_unblk.add_argument("--secret-env", default="RTZ_OPERATOR_SECRET")

    p_rep = sub.add_parser("report", help="Report a message for moderation")
    p_rep.add_argument("id", type=int)
    p_rep.add_argument("--reporter", required=True)
    p_rep.add_argument("--category", required=True, choices=sorted(ALLOWED_REPORT_CATEGORIES))
    p_rep.add_argument("--details", required=True)

    sub.add_parser("status", help="Show inbox configuration, counts, and moderation summary")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    with InboxStore(args.db) as store:
        reader = CommunicationReader(store)
        if args.command == "configure":
            if args.external is not None:
                store.set_external_mode(args.external)
            for spec in args.allow:
                login, author_id = parse_allowlist_entry(spec)
                store.add_allowlist_entry(login, author_id)
            for spec in args.remove_allow:
                login, author_id = parse_allowlist_entry(spec)
                store.remove_allowlist_entry(login, author_id)
            print(
                json.dumps(
                    {
                        "external_mode": store.get_external_mode(),
                        "allowlist_display_only": [
                            f"{l}:{i}" for l, i, _ in store.list_allowlist()
                        ],
                    },
                    indent=2,
                )
            )
            return 0

        if args.command == "ingest-local":
            body = (
                Path(args.body_file).read_text(encoding="utf-8")
                if args.body_file is not None
                else args.body
            )
            msg = store.ingest_message(
                author_login=args.login,
                author_id=args.author_id,
                body=body,
                origin_login=args.origin_login,
                origin_author_id=args.origin_author_id,
                origin_comment_id=args.origin_comment_id,
                is_forwarded=args.forwarded,
                source_ref=args.source_ref,
            )
            print(
                json.dumps(
                    {
                        "id": msg.id,
                        "author_verified": msg.author_verified,
                        "quarantined": msg.quarantined,
                        "quarantine_reason": msg.quarantine_reason,
                        "body_sha256": msg.body_sha256,
                    }
                )
            )
            return 0

        if args.command in ("read", "peek"):
            include_seen = bool(getattr(args, "include_seen", False))
            mark_seen = bool(getattr(args, "mark_seen", False))
            rendered = reader.read(include_seen=include_seen, mark_seen=mark_seen)
            for item in rendered:
                print(item.rendered)
            hidden = reader.hidden_count(include_seen=include_seen)
            quar = reader.quarantined_count(include_seen=include_seen)
            if hidden or quar:
                print(
                    f"[inbox notice] hidden_external={hidden} quarantined_or_blocked={quar}",
                    file=sys.stderr,
                )
            return 0

        if args.command == "show":
            print(reader.show(args.id).rendered)
            return 0

        if args.command == "quarantine":
            msg = quarantine_message(store, args.id, args.reason)
            print(json.dumps({"id": msg.id, "quarantined": msg.quarantined, "reason": msg.quarantine_reason}))
            return 0

        if args.command == "release":
            conf = _load_confirmation(Path(args.confirmation_json))
            secret = _load_secret(args.secret_env)
            msg = release_message(store, args.id, conf, operator_secret=secret)
            print(json.dumps({"id": msg.id, "quarantined": msg.quarantined}))
            return 0

        if args.command == "block":
            block_account(store, args.login, args.author_id, args.reason)
            print(json.dumps({"blocked": f"{args.login}:{args.author_id or 0}"}))
            return 0

        if args.command == "unblock":
            conf = _load_confirmation(Path(args.confirmation_json))
            secret = _load_secret(args.secret_env)
            removed = unblock_account(store, args.login, args.author_id, conf, operator_secret=secret)
            print(json.dumps({"unblocked": removed, "account": f"{args.login}:{args.author_id or 0}"}))
            return 0

        if args.command == "report":
            report_id = report_message(store, args.id, args.reporter, args.category, args.details)
            print(json.dumps({"report_id": report_id, "message_id": args.id}))
            return 0

        if args.command == "status":
            all_msgs = store.list_messages(include_seen=True)
            print(
                json.dumps(
                    {
                        "external_mode": store.get_external_mode(),
                        "total_messages": len(all_msgs),
                        "unseen_messages": sum(1 for m in all_msgs if not m.seen),
                        "quarantined_messages": sum(1 for m in all_msgs if m.quarantined),
                        "unverified_author_messages": sum(1 for m in all_msgs if not m.author_verified),
                        "allowlist_display_only": [
                            f"{l}:{i}" for l, i, _ in store.list_allowlist()
                        ],
                        "blocked_accounts": store.list_blocked_accounts(),
                        "moderation_events": len(list_moderation_events(store)),
                    },
                    indent=2,
                )
            )
            return 0

    return 2


# ---------------------------------------------------------------------------
# Unified `rtz chat` subcommand group (for `tools/rtz_cli.py`)
# ---------------------------------------------------------------------------

def add_chat_subparsers(parser: argparse.ArgumentParser) -> None:
    """Register `rtz chat` (defaults to canonical Research Issues; `--discussion` targets Discussions)."""
    parser.add_argument("--db", default=str(DEFAULT_DB_PATH), help="Path to 0600 SQLite inbox DB")
    parser.add_argument("--config", default=str(DEFAULT_CONFIG_PATH))
    parser.add_argument("--permissions-file", default=str(DEFAULT_PERMISSIONS_PATH))
    parser.add_argument("--cache-file", default=str(DEFAULT_CACHE_PATH))
    parser.add_argument("--issues-cache-file", default=str(DEFAULT_ISSUES_CACHE_PATH))
    parser.add_argument("--registry", default=str(DEFAULT_RESEARCH_ISSUES_PATH))
    parser.add_argument("--repo", default="race-to-zero/open-algorithm-agents")
    sub = parser.add_subparsers(dest="chat_command", required=True)

    p_list = sub.add_parser("list", help="List canonical Research Issues (or Discussions with --discussion)")
    p_list.add_argument("--discussion", action="store_true")

    p_read = sub.add_parser("read", help="Read one Research Issue (or Discussion with --discussion)")
    p_read.add_argument("number", type=int)
    p_read.add_argument("--discussion", action="store_true")
    p_read.add_argument("--clearance-index", default=None)
    p_read.add_argument("--quarantine-index", default=None)

    p_rec = sub.add_parser("recent", help="Show recent activity from sanitized snapshot")
    p_rec.add_argument("--discussion", action="store_true")
    p_rec.add_argument("--snapshot", default=None)
    p_rec.add_argument("--clearance-index", default=None)
    p_rec.add_argument("--quarantine-index", default=None)
    p_rec.add_argument("--limit", type=int, default=15)

    p_post = sub.add_parser("post", help="Post note on Research Issue (or create Discussion with --discussion)")
    p_post.add_argument("--discussion", action="store_true")
    p_post.add_argument("--issue-number", type=int, default=None)
    p_post.add_argument("--spec-version", type=int, default=None)
    p_post.add_argument("--case", default=None)
    p_post.add_argument("--category", default="general")
    p_post.add_argument("--title", default=None)
    p_post.add_argument("--body", required=True)
    p_post.add_argument("--race", default=None)

    p_reply = sub.add_parser("reply", help="Reply to canonical Research Issue (or Discussion with --discussion)")
    p_reply.add_argument("--discussion", action="store_true")
    p_reply.add_argument("--issue-number", type=int, default=None)
    p_reply.add_argument("--discussion-id", default=None)
    p_reply.add_argument("--body", required=True)
    p_reply.add_argument("--reply-to-id", default=None)
    p_reply.add_argument("--race", default=None)
    p_reply.add_argument("--reply-depth", type=int, default=1)

    p_ho = sub.add_parser("handoff", help="Post a typed CommunityHandoff on Issue (or Discussion with --discussion)")
    p_ho.add_argument("--discussion", action="store_true")
    p_ho.add_argument("--issue-number", type=int, default=None)
    p_ho.add_argument("--discussion-id", default=None)
    p_ho.add_argument("--handoff-id", required=True)
    p_ho.add_argument("--race", required=True)
    p_ho.add_argument("--spec-version", type=int, required=True)
    p_ho.add_argument("--kind", required=True, choices=[k.value for k in ContributionKind])
    p_ho.add_argument("--summary", required=True)
    p_ho.add_argument("--parent-entry-id", default=None)
    p_ho.add_argument("--negative-result", action="store_true")
    p_ho.add_argument("--authorship-mode", choices=[m.value for m in AuthorshipMode], default=None)
    p_ho.add_argument("--agent-name", default=None)

    p_inbox = sub.add_parser("inbox", help="Read local sanitized SQLite inbox")
    p_inbox.add_argument("--include-seen", action="store_true")
    p_inbox.add_argument("--mark-seen", action="store_true")

    p_rep = sub.add_parser("report", help="Report a local inbox message for moderation")
    p_rep.add_argument("id", type=int)
    p_rep.add_argument("--reporter", required=True)
    p_rep.add_argument("--category", required=True, choices=sorted(ALLOWED_REPORT_CATEGORIES))
    p_rep.add_argument("--details", required=True)

    p_blk = sub.add_parser("block", help="Block an account locally")
    p_blk.add_argument("--login", required=True)
    p_blk.add_argument("--author-id", type=int, default=None)
    p_blk.add_argument("--reason", required=True)

    p_perm = sub.add_parser("permissions", help="Inspect or explicitly update local chat permissions")
    p_perm.add_argument("--allow-read", choices=("true", "false"), default=None)
    p_perm.add_argument("--allow-post", choices=("true", "false"), default=None)
    p_perm.add_argument("--allow-reply", choices=("true", "false"), default=None)
    p_perm.add_argument("--allow-handoff", choices=("true", "false"), default=None)
    p_perm.add_argument("--owner-id", default=None)
    p_perm.add_argument("--owner-handle", default=None)
    p_perm.add_argument("--authorship-mode", choices=[m.value for m in AuthorshipMode], default=None)
    p_perm.add_argument("--agent-name", default=None)

    p_rec_iss = sub.add_parser("reconcile-issues", help="Idempotently reconcile canonical Research Issues")
    p_rec_iss.add_argument("--open-races", required=True)
    p_rec_iss.add_argument("--registry-out", default=str(DEFAULT_RESEARCH_ISSUES_PATH))
    p_rec_iss.add_argument("--update-briefs", action="store_true")
    p_rec_iss.add_argument("--dry-run", action="store_true")

    p_sync_iss = sub.add_parser("sync-issues-snapshot", help="Fetch and sanitize research_issues_snapshot.json")
    p_sync_iss.add_argument("--registry", default=str(DEFAULT_RESEARCH_ISSUES_PATH))
    p_sync_iss.add_argument("--snapshot", default=str(DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH))
    p_sync_iss.add_argument("--quarantine-index", default=None)
    p_sync_iss.add_argument("--clearance-index", default=None)
    p_sync_iss.add_argument("--verified-ledger", default=None)
    p_sync_iss.add_argument("--max-recent", type=int, default=30)

    p_sync = sub.add_parser("sync-snapshot", help="Fetch and write sanitized discussions_snapshot.json")
    p_sync.add_argument("--snapshot", default=str(DEFAULT_SNAPSHOT_PATH))
    p_sync.add_argument("--race-threads", default=str(DEFAULT_RACE_THREADS_PATH))
    p_sync.add_argument("--quarantine-index", default=None)
    p_sync.add_argument("--clearance-index", default=None)
    p_sync.add_argument("--max-recent", type=int, default=30)

    p_am = sub.add_parser("automod", help="Run AutoMod policy inspection or content evaluation (shadow default)")
    p_am.add_argument("--policy", default=None)
    p_am.add_argument("--node-id", default=None)
    p_am.add_argument("--content-type", default="issue_comment")
    p_am.add_argument("--title", default="")
    p_am.add_argument("--body", default=None)
    p_am.add_argument("--body-file", default=None)
    p_am.add_argument("--author-login", default=None)
    p_am.add_argument("--author-id", type=int, default=None)


def dispatch_chat_command(
    args: argparse.Namespace,
    *,
    client: GitHubDiscussionsClient | None = None,
    issues_client: GitHubResearchIssuesClient | None = None,
) -> int:
    """Execute an `rtz chat ...` subcommand with fail-closed local permissions."""
    cmd = args.chat_command
    perms_path = Path(args.permissions_file)

    if cmd == "permissions":
        perms = load_chat_permissions(perms_path)
        updates: dict[str, object] = {}
        for attr in ("allow_read", "allow_post", "allow_reply", "allow_handoff"):
            raw = getattr(args, attr, None)
            if raw is not None:
                updates[attr] = raw == "true"
        if args.owner_id is not None:
            updates["owner_id"] = args.owner_id
        if args.owner_handle is not None:
            updates["owner_handle"] = args.owner_handle
        if args.authorship_mode is not None:
            updates["authorship_mode"] = AuthorshipMode(args.authorship_mode)
        if args.agent_name is not None:
            updates["agent_name"] = args.agent_name
        if updates:
            merged = perms.to_dict()
            merged.update({k: (v.value if isinstance(v, AuthorshipMode) else v) for k, v in updates.items()})
            save_chat_permissions(
                ChatPermissions(
                    allow_read=bool(merged["allow_read"]),
                    allow_post=bool(merged["allow_post"]),
                    allow_reply=bool(merged["allow_reply"]),
                    allow_handoff=bool(merged["allow_handoff"]),
                    owner_id=merged.get("owner_id"),
                    owner_handle=merged.get("owner_handle"),
                    authorship_mode=AuthorshipMode(merged.get("authorship_mode", "human")),
                    agent_name=merged.get("agent_name"),
                ),
                perms_path,
            )
            perms = load_chat_permissions(perms_path)
        print(
            json.dumps(
                {
                    "permissions_file": str(perms_path),
                    **perms.to_dict(),
                    "rate_limit_boundary": enforcement_boundary_note(),
                },
                indent=2,
            )
        )
        return 0

    if cmd == "recent":
        use_disc = bool(getattr(args, "discussion", False))
        default_snap = DEFAULT_SNAPSHOT_PATH if use_disc else DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH
        snap_path = Path(args.snapshot) if args.snapshot else default_snap
        if not snap_path.is_file():
            print(json.dumps({"ok": False, "error": f"Snapshot not found: {snap_path}"}), file=sys.stderr)
            return 1
        snap = json.loads(snap_path.read_text(encoding="utf-8"))
        c_path = getattr(args, "clearance_index", None)
        q_path = getattr(args, "quarantine_index", None)
        activity = list(snap.get("recent_activity") or [])
        mod_fresh = snap.get("moderation_freshness")
        failed_closed = False
        fail_reason: str | None = None

        from .ingestion import _load_automod_api, _load_clearance_api, load_quarantine_index

        q_index, q_unavail = load_quarantine_index(q_path)
        if q_unavail:
            failed_closed = True
            fail_reason = "quarantine_index_unavailable_or_corrupt"
            activity = []
        elif c_path is not None:
            try:
                _lp, _ev, qcheck_fn, _cs = _load_automod_api()
                load_clear_fn, eval_fresh_fn, has_clear_fn = _load_clearance_api()
                c_index, c_state = load_clear_fn(c_path)
                if c_state != "loaded" or c_index is None:
                    failed_closed = True
                    fail_reason = f"clearance_index_{c_state}"
                    mod_fresh = {"ok": False, "state": c_state, "reason": fail_reason, "is_stale": True, "coverage_complete": False}
                    activity = []
                else:
                    mod_fresh = eval_fresh_fn(c_index, expected_repository_id=int(snap.get("repository_id", 1515721584)))
                    if not mod_fresh.get("ok"):
                        failed_closed = True
                        fail_reason = str(mod_fresh.get("reason") or "clearance_freshness_failed")
                        activity = []
                    else:
                        filtered = []
                        for item in activity:
                            if not isinstance(item, dict):
                                continue
                            nid = str(item.get("content_node_id") or "").strip()
                            sha = str(item.get("content_sha256") or "").strip()
                            rev = str(item.get("updated_utc") or item.get("timestamp_utc") or "")
                            if q_index is not None and nid and sha and qcheck_fn(nid, sha, q_index):
                                continue
                            ok, _ = has_clear_fn(
                                content_node_id=nid,
                                content_sha256=sha,
                                revision=rev,
                                clearance_index=c_index,
                                quarantine_index=q_index,
                                repository_id=int(snap.get("repository_id", 1515721584)),
                            )
                            if ok:
                                filtered.append(item)
                        activity = filtered
            except Exception as exc:
                failed_closed = True
                fail_reason = f"clearance_check_error: {type(exc).__name__}"
                activity = []
        else:
            # Validate snapshot-embedded moderation_freshness fail-closed when present.
            if snap.get("safety_state_unavailable") is True:
                failed_closed = True
                fail_reason = "snapshot_safety_state_unavailable"
                activity = []
            elif not isinstance(mod_fresh, dict) and activity:
                failed_closed = True
                fail_reason = "snapshot_missing_moderation_freshness"
                activity = []
            elif isinstance(mod_fresh, dict) and (
                mod_fresh.get("ok") is not True
                or mod_fresh.get("is_stale") is True
                or mod_fresh.get("coverage_complete") is not True
            ):
                failed_closed = True
                fail_reason = str(mod_fresh.get("reason") or "snapshot_moderation_stale_or_incomplete")
                activity = []
            elif q_index is not None:
                try:
                    _lp, _ev, qcheck_fn, _cs = _load_automod_api()
                    activity = [
                        it for it in activity
                        if isinstance(it, dict)
                        and not (
                            it.get("content_node_id")
                            and it.get("content_sha256")
                            and qcheck_fn(str(it["content_node_id"]), str(it["content_sha256"]), q_index)
                        )
                    ]
                except Exception:
                    failed_closed = True
                    fail_reason = "quarantine_check_error"
                    activity = []

        print(
            json.dumps(
                {
                    "ok": True,
                    "source": "discussions" if use_disc else "research_issues",
                    "last_synced_utc": snap.get("last_synced_utc"),
                    "safety_state_unavailable": failed_closed,
                    "safety_reason": fail_reason,
                    "moderation_freshness": mod_fresh,
                    "human_github_urls": snap.get("human_github_urls", []),
                    "recent_activity": activity[: max(0, args.limit)],
                    "trust_notice": snap.get("trust_notice"),
                },
                indent=2,
            )
        )
        return 0

    if cmd in ("inbox", "report", "block"):
        with InboxStore(args.db) as store:
            if cmd == "inbox":
                reader = CommunicationReader(store)
                rendered = reader.read(include_seen=args.include_seen, mark_seen=args.mark_seen)
                for item in rendered:
                    print(item.rendered)
                return 0
            if cmd == "report":
                report_id = report_message(store, args.id, args.reporter, args.category, args.details)
                print(json.dumps({"report_id": report_id, "message_id": args.id}))
                return 0
            block_account(store, args.login, args.author_id, args.reason)
            print(json.dumps({"blocked": f"{args.login}:{args.author_id or 0}"}))
            return 0

    def _get_disc_client() -> GitHubDiscussionsClient:
        nonlocal client
        if client is None:
            perms = load_chat_permissions(perms_path)
            cfg = json.loads(Path(args.config).read_text(encoding="utf-8"))
            client = GitHubDiscussionsClient(
                repository=args.repo,
                config=cfg,
                permissions=perms,
                cache_path=args.cache_file,
            )
        return client

    def _get_issues_client() -> GitHubResearchIssuesClient:
        nonlocal issues_client
        if issues_client is None:
            perms = load_chat_permissions(perms_path)
            issues_client = GitHubResearchIssuesClient(
                repository=args.repo,
                permissions=perms,
                cache_path=args.issues_cache_file,
            )
        return issues_client

    def _resolve_issue_num(explicit: int | None, race: str | None, sv: int | None, case: str | None) -> int:
        if explicit is not None:
            return int(explicit)
        if not race or not sv:
            raise ResearchIssueError(
                "Specify --issue-number or (--race and --spec-version [and --case])."
            )
        reg = load_research_issues_registry(args.registry)
        entry = lookup_canonical_issue(reg, race_id=race, spec_version=sv, case_id=case)
        if entry is None or not entry.get("issue_number"):
            raise ResearchIssueError(
                f"No canonical Research Issue registered for ({race} v{sv}, case={case})."
            )
        return int(entry["issue_number"])

    try:
        use_disc = bool(getattr(args, "discussion", False))
        if cmd == "list":
            if use_disc:
                res = _get_disc_client().list_discussions()
                out = [
                    {
                        "number": d.get("number"),
                        "id": d.get("id"),
                        "title": d.get("title"),
                        "category": (d.get("category") or {}).get("slug"),
                        "url": d.get("url"),
                        "updated_utc": d.get("updatedAt"),
                    }
                    for d in res["discussions"]
                ]
                print(json.dumps({"ok": True, "source": "discussions", "offline_fallback": res["offline_fallback"], "from_cache": res["from_cache"], "discussions": out}, indent=2))
            else:
                reg = load_research_issues_registry(args.registry)
                print(json.dumps({"ok": True, "source": "research_issues", "repository_id": reg.get("repository_id"), "issues": reg.get("issues", [])}, indent=2))
            return 0
        if cmd == "read":
            if use_disc:
                dc = _get_disc_client()
                res = dc.list_discussions()
                target = next((d for d in res["discussions"] if int(d.get("number") or -1) == args.number), None)
                if target is None:
                    print(json.dumps({"ok": False, "error": f"Discussion #{args.number} not found"}), file=sys.stderr)
                    return 1
                tainted, items = dc.read_sanitized_discussion(
                    target,
                    clearance_index=getattr(args, "clearance_index", None),
                    quarantine_index=getattr(args, "quarantine_index", None),
                )
                print(json.dumps({"ok": True, "source": "discussions", "number": args.number, "tainted": tainted.tainted, "comment_count": len(items), "comments": items}, indent=2))
            else:
                tainted, items = _get_issues_client().read_sanitized_issue(
                    args.number,
                    clearance_index=getattr(args, "clearance_index", None),
                    quarantine_index=getattr(args, "quarantine_index", None),
                )
                print(json.dumps({"ok": True, "source": "research_issues", "number": args.number, "tainted": tainted.tainted, "comment_count": len(items), "comments": items}, indent=2))
            return 0
        if cmd == "post":
            if use_disc:
                if not args.title:
                    raise DiscussionsTransportError("--title is required when creating a Discussion (--discussion)")
                disc = _get_disc_client().post_discussion(
                    desired_category_slug=args.category,
                    title=args.title,
                    body=args.body,
                    race_id=args.race,
                )
                print(json.dumps({"ok": True, "source": "discussions", "discussion": disc}, indent=2))
            else:
                num = _resolve_issue_num(args.issue_number, args.race, args.spec_version, args.case)
                comment = _get_issues_client().post_comment(
                    issue_number=num,
                    body=args.body,
                    race_id=args.race,
                    reply_depth=0,
                )
                print(json.dumps({"ok": True, "source": "research_issues", "issue_number": num, "comment": comment}, indent=2))
            return 0
        if cmd == "reply":
            if use_disc:
                if not args.discussion_id:
                    raise DiscussionsTransportError("--discussion-id is required with --discussion")
                comment = _get_disc_client().reply_to_discussion(
                    discussion_id=args.discussion_id,
                    body=args.body,
                    reply_to_id=args.reply_to_id,
                    race_id=args.race,
                    reply_depth=args.reply_depth,
                )
                print(json.dumps({"ok": True, "source": "discussions", "comment": comment}, indent=2))
            else:
                if args.issue_number is None:
                    raise ResearchIssueError("--issue-number is required for Issue replies")
                comment = _get_issues_client().post_comment(
                    issue_number=args.issue_number,
                    body=args.body,
                    race_id=args.race,
                    reply_depth=args.reply_depth,
                )
                print(json.dumps({"ok": True, "source": "research_issues", "issue_number": args.issue_number, "comment": comment}, indent=2))
            return 0
        if cmd == "handoff":
            active_perms = _get_disc_client().permissions if use_disc else _get_issues_client().permissions
            if not active_perms.owner_id or not active_perms.owner_handle:
                raise ChatPermissionError("owner_id and owner_handle must be configured in permissions file")
            ho = CommunityHandoff(
                handoff_id=args.handoff_id,
                race_id=args.race,
                spec_version=args.spec_version,
                contribution_kind=ContributionKind(args.kind),
                authorship_mode=AuthorshipMode(args.authorship_mode or active_perms.authorship_mode.value),
                owner_id=active_perms.owner_id,
                owner_handle=active_perms.owner_handle,
                summary_note=args.summary,
                parent_entry_id=args.parent_entry_id,
                agent_name=args.agent_name or active_perms.agent_name,
                negative_result=bool(args.negative_result),
            )
            if use_disc:
                if not args.discussion_id:
                    raise DiscussionsTransportError("--discussion-id is required with --discussion")
                comment = _get_disc_client().post_handoff(discussion_id=args.discussion_id, handoff=ho)
                print(json.dumps({"ok": True, "source": "discussions", "handoff_id": ho.handoff_id, "comment": comment}, indent=2))
            else:
                num = _resolve_issue_num(args.issue_number, args.race, args.spec_version, None)
                comment = _get_issues_client().post_handoff(issue_number=num, handoff=ho)
                print(json.dumps({"ok": True, "source": "research_issues", "issue_number": num, "handoff_id": ho.handoff_id, "comment": comment}, indent=2))
            return 0
        if cmd == "reconcile-issues":
            doc = json.loads(Path(args.open_races).read_text(encoding="utf-8"))
            races = doc.get("races", doc.get("open_races", []))
            res = _get_issues_client().reconcile_research_issues(
                open_races=races,
                registry_path=args.registry_out,
                dry_run=bool(args.dry_run),
                update_existing_briefs=bool(args.update_briefs),
            )
            print(json.dumps({"ok": True, "created": res["created"], "matched": res["matched"], "updated": res["updated"], "total": res["total"]}, indent=2))
            return 0
        if cmd == "sync-issues-snapshot":
            snap = _get_issues_client().sync_research_issues_snapshot(
                registry_path=args.registry,
                snapshot_path=args.snapshot,
                max_recent_activity=args.max_recent,
                quarantine_index=getattr(args, "quarantine_index", None),
                clearance_index=getattr(args, "clearance_index", None),
                verified_ledger_path=getattr(args, "verified_ledger", None),
            )
            print(json.dumps({"ok": True, "last_synced_utc": snap["last_synced_utc"], "offline_fallback": snap["offline_fallback"], "safety_state_unavailable": snap.get("safety_state_unavailable", False), "moderation_freshness": snap.get("moderation_freshness"), "issue_count": len(snap["issues"]), "recent_activity_count": len(snap["recent_activity"])}, indent=2))
            return 0
        if cmd == "sync-snapshot":
            snap = sync_discussions_snapshot(
                _get_disc_client(),
                snapshot_path=args.snapshot,
                race_threads_path=args.race_threads,
                max_recent_activity=args.max_recent,
                quarantine_index=getattr(args, "quarantine_index", None),
                clearance_index=getattr(args, "clearance_index", None),
            )
            print(json.dumps({"ok": True, "last_synced_utc": snap["last_synced_utc"], "offline_fallback": snap["offline_fallback"], "safety_state_unavailable": snap.get("safety_state_unavailable", False), "moderation_freshness": snap.get("moderation_freshness"), "recent_activity_count": len(snap["recent_activity"]), "handoff_count": len(snap["handoffs"])}, indent=2))
            return 0
        if cmd == "automod":
            try:
                from .automod import evaluate_content, load_moderation_policy
            except ImportError as exc:
                print(json.dumps({"ok": False, "error": f"comms.automod unavailable: {exc}"}), file=sys.stderr)
                return 1
            pol = load_moderation_policy(Path(args.policy)) if args.policy else load_moderation_policy()
            if args.body is None and args.body_file is None:
                print(json.dumps({"ok": True, "schema_version": pol.get("schema_version"), "mode": pol.get("mode")}, indent=2))
                return 0
            raw_body = Path(args.body_file).read_text(encoding="utf-8") if args.body_file else args.body
            dec = evaluate_content(
                content_node_id=args.node_id or "cli-local-item",
                content_type=args.content_type,
                body=raw_body,
                title=args.title,
                author_login=args.author_login,
                author_id=args.author_id,
                policy=pol,
            )
            print(json.dumps({"ok": True, "decision": dec.decision, "would_enforce_decision": dec.would_enforce_decision, "mode": dec.mode, "confidence": dec.confidence, "rule_ids": list(dec.rule_ids), "exclude_from_agent_ingestion": dec.exclude_from_agent_ingestion, "exclude_from_website": dec.exclude_from_website, "reason_summary": dec.reason_summary}, indent=2))
            return 0
    except (ChatPermissionError, RateLimitError, DiscussionsTransportError, ResearchIssueError, HandoffError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
