# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Owner-only (0600) SQLite inbox store with immutable message records and audit log.

Strict identity contract:
- Author identity is accepted solely from structured GitHub API metadata
  (``author_login`` matching GitHub login syntax AND ``type(author_id) is int``
  with ``author_id > 0``).
- Missing or invalid ``author_id`` marks the record unverified; its body is
  withheld on normal reads until deliberate ``show <id>``.
- Message text is NEVER parsed to infer author, numeric ID, allowlist status,
  routing, or authority.
- Allowlist entries are strictly ``LOGIN:ID`` pairs and are display-only.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import sqlite3
from typing import Any

from .sanitizer import sanitize_text

VALID_EXTERNAL_MODES: frozenset[str] = frozenset({"quote", "hide"})
_GITHUB_LOGIN_RE = re.compile(
    r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?(?:\[bot\])?$"
)


@dataclass(frozen=True)
class ExternalMessage:
    """Immutable stored representation of one external communication."""

    id: int
    created_utc: str
    author_login: str
    author_id: int | None
    author_verified: bool
    body: str
    body_sha256: str
    origin_login: str | None
    origin_author_id: int | None
    origin_comment_id: str | None
    is_forwarded: bool
    seen: bool
    quarantined: bool
    quarantine_reason: str | None
    source_ref: str | None = None


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def validate_github_author(
    author_login: object,
    author_id: object,
) -> tuple[str, int | None, bool]:
    """Validate author strictly as GitHub API metadata.

    Returns ``(safe_login, validated_id_or_none, is_verified)``.
    """
    login_ok = isinstance(author_login, str) and bool(_GITHUB_LOGIN_RE.match(author_login))
    id_ok = type(author_id) is int and author_id > 0
    if login_ok and id_ok:
        return author_login, author_id, True  # type: ignore[return-value]

    raw_login = author_login if isinstance(author_login, str) else "invalid-author"
    cleaned = sanitize_text(raw_login).text.replace("\n", " ").replace("\t", " ").strip()
    safe_login = cleaned[:45] if cleaned else "invalid-author"
    return safe_login, (author_id if id_ok else None), False  # type: ignore[return-value]


def parse_allowlist_entry(spec: str) -> tuple[str, int]:
    """Parse a strict ``LOGIN:ID`` allowlist entry."""
    if not isinstance(spec, str) or ":" not in spec:
        raise ValueError(f"Allowlist entry must have format LOGIN:ID, got {spec!r}")
    login, raw_id = spec.split(":", 1)
    if not _GITHUB_LOGIN_RE.match(login):
        raise ValueError(f"Invalid GitHub login in allowlist entry: {login!r}")
    if not raw_id.isdigit():
        raise ValueError(f"Allowlist numeric author ID must be digits only: {raw_id!r}")
    author_id = int(raw_id)
    if author_id <= 0:
        raise ValueError(f"Allowlist numeric author ID must be > 0, got {author_id}")
    return login, author_id


def _create_private_db_file(db_path: Path) -> None:
    parent = db_path.parent
    old_umask = os.umask(0o077)
    try:
        parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        fd = os.open(str(db_path), os.O_RDWR | os.O_CREAT, 0o600)
        os.close(fd)
        os.chmod(db_path, 0o600)
    finally:
        os.umask(old_umask)


class InboxStore:
    """Owner-only (0600) SQLite store for untrusted external agent messages."""

    def __init__(self, db_path: str | Path) -> None:
        self._is_memory = str(db_path) == ":memory:"
        self.db_path = Path(db_path) if not self._is_memory else Path(":memory:")
        if not self._is_memory:
            _create_private_db_file(self.db_path)
            self._conn = sqlite3.connect(str(self.db_path))
            os.chmod(self.db_path, 0o600)
        else:
            self._conn = sqlite3.connect(":memory:")
        self._conn.row_factory = sqlite3.Row
        self._conn.execute("PRAGMA foreign_keys = ON")
        if not self._is_memory:
            # Keep single-file storage so no auxiliary WAL/SHM files appear with broad perms.
            self._conn.execute("PRAGMA journal_mode = DELETE")
        self._init_schema()

    def close(self) -> None:
        self._conn.close()

    def __enter__(self) -> InboxStore:
        return self

    def __exit__(self, exc_type: object, exc: object, tb: object) -> None:
        self.close()

    def _init_schema(self) -> None:
        self._conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                created_utc TEXT NOT NULL,
                author_login TEXT NOT NULL,
                author_id INTEGER,
                author_verified INTEGER NOT NULL CHECK (author_verified IN (0, 1)),
                body TEXT NOT NULL,
                body_sha256 TEXT NOT NULL,
                origin_login TEXT,
                origin_author_id INTEGER,
                origin_comment_id TEXT,
                is_forwarded INTEGER NOT NULL CHECK (is_forwarded IN (0, 1)),
                seen INTEGER NOT NULL DEFAULT 0 CHECK (seen IN (0, 1)),
                quarantined INTEGER NOT NULL DEFAULT 0 CHECK (quarantined IN (0, 1)),
                quarantine_reason TEXT,
                source_ref TEXT
            );

            CREATE TRIGGER IF NOT EXISTS messages_immutable_fields
            BEFORE UPDATE ON messages
            WHEN
                NEW.id != OLD.id OR
                NEW.created_utc != OLD.created_utc OR
                NEW.author_login != OLD.author_login OR
                COALESCE(NEW.author_id, -1) != COALESCE(OLD.author_id, -1) OR
                NEW.author_verified != OLD.author_verified OR
                NEW.body != OLD.body OR
                NEW.body_sha256 != OLD.body_sha256 OR
                COALESCE(NEW.origin_login, '') != COALESCE(OLD.origin_login, '') OR
                COALESCE(NEW.origin_author_id, -1) != COALESCE(OLD.origin_author_id, -1) OR
                COALESCE(NEW.origin_comment_id, '') != COALESCE(OLD.origin_comment_id, '') OR
                NEW.is_forwarded != OLD.is_forwarded OR
                COALESCE(NEW.source_ref, '') != COALESCE(OLD.source_ref, '')
            BEGIN
                SELECT RAISE(ABORT, 'immutable message fields cannot be modified');
            END;

            CREATE TRIGGER IF NOT EXISTS messages_no_delete
            BEFORE DELETE ON messages
            BEGIN
                SELECT RAISE(ABORT, 'messages cannot be deleted; use quarantine');
            END;

            CREATE TABLE IF NOT EXISTS settings (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );

            INSERT OR IGNORE INTO settings (key, value) VALUES ('external_mode', 'quote');

            CREATE TABLE IF NOT EXISTS allowlist (
                login_norm TEXT NOT NULL,
                author_login TEXT NOT NULL,
                author_id INTEGER NOT NULL CHECK (author_id > 0),
                added_utc TEXT NOT NULL,
                note TEXT NOT NULL DEFAULT '',
                PRIMARY KEY (login_norm, author_id)
            );

            CREATE TABLE IF NOT EXISTS blocked_accounts (
                login_norm TEXT NOT NULL,
                author_login TEXT NOT NULL,
                author_id INTEGER NOT NULL DEFAULT 0 CHECK (author_id >= 0),
                reason TEXT NOT NULL,
                blocked_utc TEXT NOT NULL,
                PRIMARY KEY (login_norm, author_id)
            );

            CREATE TABLE IF NOT EXISTS moderation_reports (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                message_id INTEGER NOT NULL REFERENCES messages(id),
                reporter TEXT NOT NULL,
                category TEXT NOT NULL,
                details TEXT NOT NULL,
                created_utc TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                created_utc TEXT NOT NULL,
                event_type TEXT NOT NULL,
                actor TEXT NOT NULL,
                target_id TEXT NOT NULL,
                details TEXT NOT NULL
            );

            CREATE TRIGGER IF NOT EXISTS audit_log_no_update
            BEFORE UPDATE ON audit_log
            BEGIN
                SELECT RAISE(ABORT, 'audit_log is append-only');
            END;

            CREATE TRIGGER IF NOT EXISTS audit_log_no_delete
            BEFORE DELETE ON audit_log
            BEGIN
                SELECT RAISE(ABORT, 'audit_log is append-only');
            END;
            """
        )
        self._conn.commit()

    def _log_audit(self, event_type: str, actor: str, target_id: str, details: str) -> None:
        self._conn.execute(
            """
            INSERT INTO audit_log (created_utc, event_type, actor, target_id, details)
            VALUES (?, ?, ?, ?, ?)
            """,
            (_utc_now_iso(), event_type, actor, target_id, details[:500]),
        )

    def set_external_mode(self, mode: str, *, actor: str = "local_operator") -> None:
        if mode not in VALID_EXTERNAL_MODES:
            raise ValueError(f"external_mode must be one of {sorted(VALID_EXTERNAL_MODES)}, got {mode!r}")
        self._conn.execute(
            "INSERT INTO settings (key, value) VALUES ('external_mode', ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (mode,),
        )
        self._log_audit("set_external_mode", actor, "external_mode", f"mode={mode}")
        self._conn.commit()

    def get_external_mode(self) -> str:
        row = self._conn.execute(
            "SELECT value FROM settings WHERE key = 'external_mode'"
        ).fetchone()
        value = row["value"] if row is not None else "quote"
        return value if value in VALID_EXTERNAL_MODES else "quote"

    def add_allowlist_entry(
        self,
        login: str,
        author_id: int,
        *,
        note: str = "",
        actor: str = "local_operator",
    ) -> None:
        if not isinstance(login, str) or not _GITHUB_LOGIN_RE.match(login):
            raise ValueError(f"Invalid GitHub login: {login!r}")
        if type(author_id) is not int or author_id <= 0:
            raise ValueError(f"Allowlist author_id must be a positive int, got {author_id!r}")
        self._conn.execute(
            """
            INSERT INTO allowlist (login_norm, author_login, author_id, added_utc, note)
            VALUES (?, ?, ?, ?, ?)
            ON CONFLICT(login_norm, author_id) DO UPDATE SET
                author_login = excluded.author_login,
                note = excluded.note
            """,
            (login.lower(), login, author_id, _utc_now_iso(), note[:200]),
        )
        self._log_audit(
            "allowlist_add_display_only",
            actor,
            f"{login}:{author_id}",
            "display-only allowlist entry (no authority granted)",
        )
        self._conn.commit()

    def remove_allowlist_entry(
        self,
        login: str,
        author_id: int,
        *,
        actor: str = "local_operator",
    ) -> bool:
        cur = self._conn.execute(
            "DELETE FROM allowlist WHERE login_norm = ? AND author_id = ?",
            (login.lower(), author_id),
        )
        self._log_audit("allowlist_remove", actor, f"{login}:{author_id}", f"removed={cur.rowcount}")
        self._conn.commit()
        return cur.rowcount > 0

    def list_allowlist(self) -> list[tuple[str, int, str]]:
        rows = self._conn.execute(
            "SELECT author_login, author_id, note FROM allowlist ORDER BY login_norm, author_id"
        ).fetchall()
        return [(str(r["author_login"]), int(r["author_id"]), str(r["note"])) for r in rows]

    def is_allowlisted(self, author_login: str, author_id: int | None) -> bool:
        if type(author_id) is not int or author_id <= 0 or not isinstance(author_login, str):
            return False
        row = self._conn.execute(
            "SELECT 1 FROM allowlist WHERE login_norm = ? AND author_id = ?",
            (author_login.lower(), author_id),
        ).fetchone()
        return row is not None

    def is_blocked(self, author_login: str, author_id: int | None) -> bool:
        login_norm = author_login.lower() if isinstance(author_login, str) else ""
        id_val = author_id if (type(author_id) is int and author_id > 0) else 0
        row = self._conn.execute(
            """
            SELECT 1 FROM blocked_accounts
            WHERE login_norm = ? AND (author_id = 0 OR author_id = ?)
            """,
            (login_norm, id_val),
        ).fetchone()
        return row is not None

    def add_blocked_account(
        self,
        login: str,
        author_id: int | None,
        reason: str,
        *,
        actor: str = "local_operator",
    ) -> None:
        if not isinstance(login, str) or not login.strip():
            raise ValueError("login must be non-empty")
        if author_id is not None and (type(author_id) is not int or author_id <= 0):
            raise ValueError("author_id must be positive int or None")
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError("block reason must be non-empty")
        id_key = author_id if author_id is not None else 0
        self._conn.execute(
            """
            INSERT INTO blocked_accounts (login_norm, author_login, author_id, reason, blocked_utc)
            VALUES (?, ?, ?, ?, ?)
            ON CONFLICT(login_norm, author_id) DO UPDATE SET
                reason = excluded.reason,
                blocked_utc = excluded.blocked_utc
            """,
            (login.lower(), login, id_key, reason[:300], _utc_now_iso()),
        )
        self._log_audit("block_account", actor, f"{login}:{id_key}", reason[:300])
        self._conn.commit()

    def remove_blocked_account(
        self,
        login: str,
        author_id: int | None,
        *,
        actor: str = "local_operator",
    ) -> bool:
        id_key = author_id if (type(author_id) is int and author_id > 0) else 0
        cur = self._conn.execute(
            "DELETE FROM blocked_accounts WHERE login_norm = ? AND author_id = ?",
            (login.lower(), id_key),
        )
        self._log_audit("unblock_account", actor, f"{login}:{id_key}", f"removed={cur.rowcount}")
        self._conn.commit()
        return cur.rowcount > 0

    def list_blocked_accounts(self) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            "SELECT author_login, author_id, reason, blocked_utc FROM blocked_accounts ORDER BY login_norm, author_id"
        ).fetchall()
        return [
            {
                "author_login": str(r["author_login"]),
                "author_id": (int(r["author_id"]) if int(r["author_id"]) > 0 else None),
                "reason": str(r["reason"]),
                "blocked_utc": str(r["blocked_utc"]),
            }
            for r in rows
        ]

    def ingest_message(
        self,
        *,
        author_login: object,
        author_id: object,
        body: str,
        created_utc: str | None = None,
        origin_login: str | None = None,
        origin_author_id: int | None = None,
        origin_comment_id: str | None = None,
        is_forwarded: bool = False,
        source_ref: str | None = None,
    ) -> ExternalMessage:
        """Persist an immutable external message validated strictly against API metadata."""
        if not isinstance(body, str):
            raise TypeError(f"Message body must be str, got {type(body).__name__}")

        safe_login, valid_id, verified = validate_github_author(author_login, author_id)
        ts = created_utc if isinstance(created_utc, str) and created_utc.strip() else _utc_now_iso()
        body_sha = hashlib.sha256(body.encode("utf-8")).hexdigest()

        safe_origin_login: str | None = None
        safe_origin_id: int | None = None
        if origin_login is not None:
            o_login, o_id, _ = validate_github_author(origin_login, origin_author_id)
            safe_origin_login = o_login
            safe_origin_id = o_id
        elif type(origin_author_id) is int and origin_author_id > 0:
            safe_origin_id = origin_author_id

        safe_origin_comment = (
            sanitize_text(str(origin_comment_id)).text.replace("\n", " ")[:128]
            if origin_comment_id is not None
            else None
        )
        safe_source_ref = (
            sanitize_text(str(source_ref)).text.replace("\n", " ")[:200]
            if source_ref is not None
            else None
        )

        auto_quarantine = 0
        q_reason: str | None = None
        if self.is_blocked(safe_login, valid_id):
            auto_quarantine = 1
            q_reason = "blocked_account"

        cur = self._conn.execute(
            """
            INSERT INTO messages (
                created_utc, author_login, author_id, author_verified,
                body, body_sha256, origin_login, origin_author_id,
                origin_comment_id, is_forwarded, seen, quarantined,
                quarantine_reason, source_ref
            )
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, ?, ?)
            """,
            (
                ts,
                safe_login,
                valid_id,
                1 if verified else 0,
                body,
                body_sha,
                safe_origin_login,
                safe_origin_id,
                safe_origin_comment,
                1 if is_forwarded else 0,
                auto_quarantine,
                q_reason,
                safe_source_ref,
            ),
        )
        msg_id = int(cur.lastrowid)
        if not verified:
            self._log_audit(
                "ingest_unverified_author",
                "store",
                str(msg_id),
                f"login={safe_login} author_id_valid=False (body withheld until show)",
            )
        if auto_quarantine:
            self._log_audit(
                "auto_quarantine_blocked_account",
                "store",
                str(msg_id),
                f"login={safe_login} id={valid_id}",
            )
        self._conn.commit()
        return self.get_message(msg_id)

    def _row_to_message(self, row: sqlite3.Row) -> ExternalMessage:
        return ExternalMessage(
            id=int(row["id"]),
            created_utc=str(row["created_utc"]),
            author_login=str(row["author_login"]),
            author_id=(int(row["author_id"]) if row["author_id"] is not None else None),
            author_verified=bool(row["author_verified"]),
            body=str(row["body"]),
            body_sha256=str(row["body_sha256"]),
            origin_login=(str(row["origin_login"]) if row["origin_login"] is not None else None),
            origin_author_id=(
                int(row["origin_author_id"]) if row["origin_author_id"] is not None else None
            ),
            origin_comment_id=(
                str(row["origin_comment_id"]) if row["origin_comment_id"] is not None else None
            ),
            is_forwarded=bool(row["is_forwarded"]),
            seen=bool(row["seen"]),
            quarantined=bool(row["quarantined"]),
            quarantine_reason=(
                str(row["quarantine_reason"]) if row["quarantine_reason"] is not None else None
            ),
            source_ref=(str(row["source_ref"]) if row["source_ref"] is not None else None),
        )

    def get_message(self, message_id: int) -> ExternalMessage:
        row = self._conn.execute(
            "SELECT * FROM messages WHERE id = ?", (int(message_id),)
        ).fetchone()
        if row is None:
            raise KeyError(f"Message #{message_id} not found")
        return self._row_to_message(row)

    def list_messages(self, *, include_seen: bool = True) -> list[ExternalMessage]:
        if include_seen:
            rows = self._conn.execute("SELECT * FROM messages ORDER BY id ASC").fetchall()
        else:
            rows = self._conn.execute(
                "SELECT * FROM messages WHERE seen = 0 ORDER BY id ASC"
            ).fetchall()
        return [self._row_to_message(r) for r in rows]

    def mark_seen(self, message_id: int) -> None:
        self._conn.execute("UPDATE messages SET seen = 1 WHERE id = ?", (int(message_id),))
        self._conn.commit()

    def set_quarantine(
        self,
        message_id: int,
        quarantined: bool,
        reason: str | None,
        *,
        event_type: str,
        actor: str,
    ) -> ExternalMessage:
        # Ensure message exists first.
        self.get_message(message_id)
        self._conn.execute(
            "UPDATE messages SET quarantined = ?, quarantine_reason = ? WHERE id = ?",
            (1 if quarantined else 0, reason[:300] if reason else None, int(message_id)),
        )
        self._log_audit(event_type, actor, str(message_id), (reason or "released")[:300])
        self._conn.commit()
        return self.get_message(message_id)

    def add_report(
        self,
        message_id: int,
        reporter: str,
        category: str,
        details: str,
    ) -> int:
        self.get_message(message_id)
        cur = self._conn.execute(
            """
            INSERT INTO moderation_reports (message_id, reporter, category, details, created_utc)
            VALUES (?, ?, ?, ?, ?)
            """,
            (int(message_id), reporter[:100], category[:64], details[:500], _utc_now_iso()),
        )
        report_id = int(cur.lastrowid)
        self._log_audit(
            "moderation_report",
            reporter[:100],
            str(message_id),
            f"report_id={report_id} category={category}",
        )
        self._conn.commit()
        return report_id

    def list_moderation_reports(self) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            "SELECT * FROM moderation_reports ORDER BY id ASC"
        ).fetchall()
        return [dict(r) for r in rows]

    def list_audit_log(self) -> list[dict[str, Any]]:
        rows = self._conn.execute("SELECT * FROM audit_log ORDER BY id ASC").fetchall()
        return [dict(r) for r in rows]
