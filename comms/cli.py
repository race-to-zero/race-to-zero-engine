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
from .moderation import (
    ALLOWED_REPORT_CATEGORIES,
    block_account,
    list_moderation_events,
    quarantine_message,
    release_message,
    report_message,
    unblock_account,
)
from .store import InboxStore, parse_allowlist_entry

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


if __name__ == "__main__":
    raise SystemExit(main())
