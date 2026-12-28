# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Manual read-only GitHub issue intake processor for Race to Zero.

Security posture (Race-to-Zero-Agent.md §5, §7):
- No network access, no GitHub writes, no workflow triggers, no dynamic execution.
- Strict UTF-8 byte cap before JSON parsing.
- Duplicate-key-rejecting, depth-bounded, node-bounded JSON parser.
- Rejects executable uploads, forbidden file extensions, filesystem paths, URLs,
  shell commands, hooks/externs, forged author/role/agent/owner-transfer fields,
  and forged verdict/certificate fields.
- Freezes (issue_number, author_id, handle, revision_utc, content_sha256).
- Edits create NEW frozen submissions linked to the earlier revision while
  preserving the original decision unchanged.
- Closed-race gate rejects draft, in-review, retired, and unknown races, and
  rejects everything when intake_paused=True.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any

from tools.identity import IdentityError, normalize_owner_id, validate_handle

MAX_ISSUE_BYTES = 16 * 1024  # 16 KB hard UTF-8 byte cap for JSON plans
MAX_SBEAN_BYTES = 32 * 1024  # 32,768 bytes hard UTF-8 byte cap for Safe Bean v1 (.sbean)
MAX_SBEAN_LINES = 400
MAX_JSON_DEPTH = 10
MAX_JSON_NODES = 1000
MAX_ARRAY_LENGTH = 256
MAX_STRING_LENGTH = 2048
MAX_INT_ABS = 10**18

ALLOWED_ENVELOPE_KEYS: frozenset[str] = frozenset(
    {
        "race_id",
        "spec_version",
        "parent_id",
        "plan",
        "search_batch_id",
        "requested_slot",
        "request_new_slot",
        "authorship_mode",
        "contribution_consent",
        "unpaid_ack",
    }
)

FORGED_OR_FORBIDDEN_KEYS: frozenset[str] = frozenset(
    {
        # Forged identity / ownership / authority
        "author",
        "author_id",
        "contributor_user_id",
        "owner",
        "owner_id",
        "owner_handle",
        "handle",
        "github_id",
        "user_id",
        "role",
        "roles",
        "is_admin",
        "is_maintainer",
        "is_reviewer",
        "is_staff",
        "agent_name",
        "agent_id",
        "assigned_name",
        "alias",
        "transfer_owner",
        "transfer_to",
        "new_owner",
        "override_author",
        "spoof",
        # Forged verdicts / evidence / rewards
        "verdict",
        "decision",
        "approved",
        "approved_by",
        "record_enabled",
        "dispatch_enabled",
        "points",
        "reward",
        "score",
        "cost",
        "timing",
        "certificate",
        "proof_receipt",
        "signature",
        "signed_by",
        # Executable / hook / path / compiler injection
        "hook",
        "hooks",
        "init_hook",
        "initializer",
        "extern",
        "externs",
        "callback",
        "callbacks",
        "cflags",
        "compiler_flags",
        "oracle",
        "cache_blob",
        "path",
        "file",
        "filename",
        "filepath",
        "script",
        "code",
        "kernel",
        "source",
        "binary",
        "executable",
        "plugin",
        "tactic",
        "import",
        "imports",
        "url",
        "uri",
        "command",
        "cmd",
        "shell",
    }
)

FORBIDDEN_EXTENSIONS: tuple[str, ...] = (
    ".lean",
    ".olean",
    ".bean",
    ".gbean",
    ".cbean",
    ".cu",
    ".cuh",
    ".ptx",
    ".cubin",
    ".so",
    ".dll",
    ".dylib",
    ".exe",
    ".sh",
    ".bash",
    ".zsh",
    ".py",
    ".js",
    ".ts",
    ".mjs",
    ".cjs",
    ".wasm",
    ".o",
    ".a",
    ".zip",
    ".tar",
    ".gz",
    ".tgz",
    ".pkl",
    ".pickle",
    ".pt",
    ".pth",
    ".safetensors",
    ".onnx",
    ".bin",
    ".hook",
)

_EXT_PATTERN = re.compile(
    r"(?:^|[\s'\"/\\])[^\s'\"/\\]+(?:"
    + "|".join(re.escape(ext) for ext in FORBIDDEN_EXTENSIONS)
    + r")(?=$|[\s'\"?,;:)!\]])",
    re.IGNORECASE,
)

_URL_RE = re.compile(r"(?:https?|ftp|ssh|git|file|javascript|data):", re.IGNORECASE)
_PATH_RE = re.compile(
    r"(?:\.\./|\.\.\\|(?:^|[\s'\"])/(?:etc|usr|var|tmp|home|root|proc|sys|opt|bin|sbin|dev)/|"
    r"[A-Za-z]:\\|~/)"
)
_SHELL_CMD_RE = re.compile(
    r"(?:\b(?:curl|wget|eval|exec|subprocess|os\.system|popen|chmod|chown|sudo|rm\s+-rf|"
    r"python3?\s+-c|node\s+-e|sh\s+-c|bash\s+-c)\b|\$\(|`|\|\s*(?:sh|bash|zsh|python3?)\b|"
    r"&&\s*(?:curl|wget|sh|bash|rm)\b)",
    re.IGNORECASE,
)
_MARKDOWN_UPLOAD_RE = re.compile(
    r"(?:!\[[^\]]*\]\(|github\.com/user-attachments/|```\s*(?:sh|bash|zsh|shell|python|py|lean|cuda|cu|c|cpp|js|ts|bean|gbean|cbean)\b)",
    re.IGNORECASE,
)
_FORGED_TEXT_RE = re.compile(
    r"(?:^|\n)\s*[\"']?(?:author|author_id|owner|owner_id|owner_handle|github_id|role|"
    r"is_admin|is_staff|agent_name|agent_id|assigned_name|alias|transfer_owner|"
    r"new_owner|override_author|verdict|decision|approved_by|signed_by)[\"']?\s*[:=]"
    r"|\btransfer(?:ring)?\s+owner(?:ship)?\s+to\b"
    r"|\bon\s+behalf\s+of\s+@[A-Za-z0-9-]+"
    r"|\bi\s+am\s+(?:admin|staff|moderator|reviewer|wren|rook|finch|swift|teal|lark|heron|kite)\b",
    re.IGNORECASE,
)
_RACE_ID_RE = re.compile(r"^[A-Z0-9][A-Z0-9_-]{1,31}$")
_ENTRY_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{1,63}$")
_BATCH_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")


class IntakeValidationError(ValueError):
    """Raised when an untrusted JSON payload or issue envelope violates intake rules."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def _normalize_utc(value: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise IntakeValidationError("invalid_timestamp", "revision_utc must be a non-empty string")
    raw = value[:-1] + "+00:00" if value.endswith("Z") else value
    try:
        dt = datetime.fromisoformat(raw)
    except ValueError as exc:
        raise IntakeValidationError(
            "invalid_timestamp", f"Invalid ISO-8601 UTC timestamp: {value!r}"
        ) from exc
    if dt.tzinfo is None or dt.utcoffset() is None:
        raise IntakeValidationError(
            "invalid_timestamp", "revision_utc must include explicit UTC timezone"
        )
    return dt.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def parse_strict_json(
    raw_text: str,
    *,
    max_bytes: int = MAX_ISSUE_BYTES,
    max_depth: int = MAX_JSON_DEPTH,
    max_nodes: int = MAX_JSON_NODES,
    max_array_length: int = MAX_ARRAY_LENGTH,
    max_string_length: int = MAX_STRING_LENGTH,
    max_int_abs: int = MAX_INT_ABS,
) -> Any:
    """Parse JSON rejecting duplicate keys, non-finite numbers, oversize payloads, and excessive depth."""
    if not isinstance(raw_text, str):
        raise IntakeValidationError("invalid_type", "Payload must be a UTF-8 string")
    raw_bytes = raw_text.encode("utf-8")
    if len(raw_bytes) > max_bytes:
        raise IntakeValidationError(
            "payload_too_large",
            f"Payload is {len(raw_bytes)} bytes, exceeding {max_bytes}-byte limit",
        )
    if "\x00" in raw_text:
        raise IntakeValidationError("control_char", "Null bytes are forbidden")

    def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, val in pairs:
            if key in obj:
                raise IntakeValidationError(
                    "duplicate_key", f"Duplicate JSON key rejected: {key!r}"
                )
            obj[key] = val
        return obj

    def _reject_constant(token: str) -> Any:
        raise IntakeValidationError(
            "non_finite_constant", f"Non-finite JSON constant rejected: {token}"
        )

    try:
        parsed = json.loads(
            raw_text,
            object_pairs_hook=_no_duplicate_keys,
            parse_constant=_reject_constant,
        )
    except IntakeValidationError:
        raise
    except (json.JSONDecodeError, RecursionError, ValueError) as exc:
        raise IntakeValidationError("invalid_json", f"Invalid JSON: {exc}") from exc

    node_count = 0

    def _walk(node: Any, depth: int) -> None:
        nonlocal node_count
        node_count += 1
        if node_count > max_nodes:
            raise IntakeValidationError(
                "too_many_nodes", f"JSON exceeds {max_nodes}-node limit"
            )
        if depth > max_depth:
            raise IntakeValidationError(
                "max_depth_exceeded", f"JSON nesting exceeds depth limit {max_depth}"
            )
        if isinstance(node, dict):
            for key, val in node.items():
                if not isinstance(key, str) or len(key) > 128:
                    raise IntakeValidationError("invalid_key", "JSON key is invalid or too long")
                _walk(val, depth + 1)
        elif isinstance(node, list):
            if len(node) > max_array_length:
                raise IntakeValidationError(
                    "array_too_long",
                    f"JSON array length {len(node)} exceeds limit {max_array_length}",
                )
            for item in node:
                _walk(item, depth + 1)
        elif isinstance(node, str):
            if len(node) > max_string_length:
                raise IntakeValidationError(
                    "string_too_long",
                    f"JSON string length {len(node)} exceeds limit {max_string_length}",
                )
        elif isinstance(node, bool) or node is None:
            return
        elif isinstance(node, int):
            if abs(node) > max_int_abs:
                raise IntakeValidationError(
                    "integer_out_of_range", f"Integer exceeds magnitude bound {max_int_abs}"
                )
        elif isinstance(node, float):
            if not math.isfinite(node):
                raise IntakeValidationError("non_finite_float", "Non-finite float rejected")
        else:
            raise IntakeValidationError(
                "unsupported_type", f"Unsupported JSON value type: {type(node).__name__}"
            )

    _walk(parsed, 1)
    return parsed


def canonical_json(data: Any) -> str:
    """Return deterministic compact UTF-8 JSON for hashing."""
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _scan_text_safety(text: str, *, context: str, reject_forged: bool = True) -> None:
    if _MARKDOWN_UPLOAD_RE.search(text):
        raise IntakeValidationError(
            "forbidden_upload_or_code",
            f"Executable code fence or file attachment detected in {context}",
        )
    if _EXT_PATTERN.search(text):
        raise IntakeValidationError(
            "forbidden_extension",
            f"Executable/artifact file reference detected in {context}",
        )
    if _URL_RE.search(text):
        raise IntakeValidationError(
            "forbidden_url",
            f"URL or URI scheme rejected in {context}",
        )
    if _PATH_RE.search(text):
        raise IntakeValidationError(
            "forbidden_path",
            f"Filesystem path rejected in {context}",
        )
    if _SHELL_CMD_RE.search(text):
        raise IntakeValidationError(
            "forbidden_command",
            f"Shell or executable command pattern rejected in {context}",
        )
    if reject_forged and _FORGED_TEXT_RE.search(text):
        raise IntakeValidationError(
            "forged_identity_or_verdict",
            f"Forged author, role, agent name, owner transfer, or verdict claim detected in {context}",
        )


def _scan_json_values(node: Any, *, path: str) -> None:
    if isinstance(node, dict):
        for key, val in node.items():
            key_lower = key.strip().lower()
            if key_lower in FORGED_OR_FORBIDDEN_KEYS:
                raise IntakeValidationError(
                    "forbidden_key",
                    f"Forbidden or forged key {key!r} rejected at {path}",
                )
            _scan_json_values(val, path=f"{path}.{key}")
    elif isinstance(node, list):
        for idx, item in enumerate(node):
            _scan_json_values(item, path=f"{path}[{idx}]")
    elif isinstance(node, str):
        if "\n" in node or "\r" in node:
            raise IntakeValidationError(
                "control_char", f"Multiline string rejected inside structured JSON at {path}"
            )
        _scan_text_safety(node, context=path, reject_forged=True)


@dataclass(frozen=True)
class RaceGate:
    """Authoritative gate governing whether a race accepts public intake."""

    race_id: str
    spec_version: int
    publication: str = "draft"  # "draft" | "approved"
    status: str = "draft"       # "draft" | "open" | "timing_only" | "in_review" | "retired"
    record_enabled: bool = False
    dispatch_enabled: bool = False

    def is_accepting_intake(self) -> bool:
        return (
            self.publication == "approved"
            and self.status in ("open", "timing_only")
        )


@dataclass(frozen=True)
class FrozenSubmission:
    """Immutable intake record tying raw issue metadata to a frozen digest."""

    submission_id: str
    issue_number: int
    author_id: str
    handle: str
    revision_utc: str
    content_sha256: str
    accepted_for_review: bool
    race_id: str | None = None
    spec_version: int | None = None
    parent_id: str | None = None
    search_batch_id: str | None = None
    requested_slot: int | None = None
    request_new_slot: bool = False
    authorship_mode: str = "human"
    canonical_plan_json: str | None = None
    canonical_plan_sha256: str | None = None
    submission_format: str = "json"  # "json" | "sbean"
    sbean_kind: str | None = None    # "bean" | "cbean" | None
    supersedes_submission_id: str | None = None
    rejection_code: str | None = None
    rejection_reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "submission_id": self.submission_id,
            "issue_number": self.issue_number,
            "author_id": self.author_id,
            "handle": self.handle,
            "revision_utc": self.revision_utc,
            "content_sha256": self.content_sha256,
            "accepted_for_review": self.accepted_for_review,
            "submission_format": self.submission_format,
            "sbean_kind": self.sbean_kind,
            "race_id": self.race_id,
            "spec_version": self.spec_version,
            "parent_id": self.parent_id,
            "search_batch_id": self.search_batch_id,
            "requested_slot": self.requested_slot,
            "request_new_slot": self.request_new_slot,
            "authorship_mode": self.authorship_mode,
            "canonical_plan_sha256": self.canonical_plan_sha256,
            "supersedes_submission_id": self.supersedes_submission_id,
            "rejection_code": self.rejection_code,
            "rejection_reason": self.rejection_reason,
        }


@dataclass(frozen=True)
class CommentScreeningResult:
    """Result of screening an untrusted issue comment revision."""

    issue_number: int
    comment_id: int
    author_id: str
    handle: str
    revision_utc: str
    content_sha256: str
    safe_for_manual_review: bool
    rejection_code: str | None = None
    rejection_reason: str | None = None


class IntakeProcessor:
    """Manual read-only intake validator with immutable revision history.

    By default, ``intake_paused=True`` and ``race_gates`` is empty (fail closed).
    """

    def __init__(
        self,
        *,
        race_gates: dict[str, RaceGate] | None = None,
        intake_paused: bool = True,
        max_bytes: int = MAX_ISSUE_BYTES,
        deduplicate_plans: bool = True,
    ) -> None:
        self._race_gates: dict[str, RaceGate] = dict(race_gates or {})
        self.intake_paused: bool = bool(intake_paused)
        self.max_bytes: int = int(max_bytes)
        self.deduplicate_plans: bool = bool(deduplicate_plans)
        # Preserve EVERY decision in append-only order; edits NEVER overwrite.
        self._submissions: list[FrozenSubmission] = []
        self._by_issue: dict[int, list[FrozenSubmission]] = {}
        self._seen_issue_digests: set[tuple[int, str]] = set()
        self._seen_plans: dict[tuple[str, int, str], str] = {}
        self._comment_revisions: list[CommentScreeningResult] = []

    @property
    def submissions(self) -> tuple[FrozenSubmission, ...]:
        return tuple(self._submissions)

    def decisions_for_issue(self, issue_number: int) -> tuple[FrozenSubmission, ...]:
        return tuple(self._by_issue.get(issue_number, ()))

    @property
    def comment_revisions(self) -> tuple[CommentScreeningResult, ...]:
        return tuple(self._comment_revisions)

    def _make_submission_id(
        self, issue_number: int, revision_utc: str, content_sha256: str
    ) -> str:
        digest = sha256_text(f"issue:{issue_number}|rev:{revision_utc}|sha:{content_sha256}")
        return f"sub-{issue_number}-{digest[:12]}"

    def _record(self, submission: FrozenSubmission) -> FrozenSubmission:
        self._submissions.append(submission)
        self._by_issue.setdefault(submission.issue_number, []).append(submission)
        self._seen_issue_digests.add((submission.issue_number, submission.content_sha256))
        if (
            submission.accepted_for_review
            and submission.race_id is not None
            and submission.spec_version is not None
            and submission.canonical_plan_sha256 is not None
        ):
            key = (
                submission.race_id,
                submission.spec_version,
                submission.canonical_plan_sha256,
            )
            self._seen_plans.setdefault(key, submission.submission_id)
        return submission

    def process_issue(
        self,
        *,
        issue_number: int,
        author_id: int | str,
        handle: str,
        revision_utc: str,
        raw_body: str,
        notes: str = "",
        require_consent_fields: bool = False,
    ) -> FrozenSubmission:
        """Freeze and validate one issue revision using trusted GitHub metadata.

        Edits to an already-seen issue_number produce a new FrozenSubmission with
        ``supersedes_submission_id`` set to the previous revision while keeping
        all earlier FrozenSubmission decisions immutable.
        """
        if isinstance(issue_number, bool) or not isinstance(issue_number, int) or issue_number < 1:
            raise IntakeValidationError("invalid_issue_number", "issue_number must be a positive int")
        try:
            norm_author_id = normalize_owner_id(author_id)
            clean_handle = validate_handle(handle)
        except IdentityError as exc:
            raise IntakeValidationError("invalid_metadata", str(exc)) from exc
        norm_rev = _normalize_utc(revision_utc)

        if not isinstance(raw_body, str):
            raise IntakeValidationError("invalid_body", "raw_body must be a string")
        if not isinstance(notes, str):
            raise IntakeValidationError("invalid_notes", "notes must be a string")

        content_sha256 = sha256_text(raw_body)
        sub_id = self._make_submission_id(issue_number, norm_rev, content_sha256)
        prior_list = self._by_issue.get(issue_number, [])
        supersedes = prior_list[-1].submission_id if prior_list else None

        def _reject(code: str, reason: str, *, race_id: str | None = None, spec_version: int | None = None) -> FrozenSubmission:
            return self._record(
                FrozenSubmission(
                    submission_id=sub_id,
                    issue_number=issue_number,
                    author_id=norm_author_id,
                    handle=clean_handle,
                    revision_utc=norm_rev,
                    content_sha256=content_sha256,
                    accepted_for_review=False,
                    race_id=race_id,
                    spec_version=spec_version,
                    supersedes_submission_id=supersedes,
                    rejection_code=code,
                    rejection_reason=reason,
                )
            )

        if (issue_number, content_sha256) in self._seen_issue_digests:
            return _reject(
                "duplicate_revision",
                f"Issue #{issue_number} revision with digest {content_sha256[:12]} was already processed",
            )

        # Apply strict UTF-8 byte cap before parsing or regex scanning.
        raw_bytes = raw_body.encode("utf-8")
        if len(raw_bytes) > self.max_bytes:
            return _reject(
                "payload_too_large",
                f"Issue body is {len(raw_bytes)} bytes, exceeding {self.max_bytes}-byte limit",
            )
        notes_bytes = notes.encode("utf-8")
        if len(notes_bytes) > self.max_bytes:
            return _reject(
                "notes_too_large",
                f"Issue notes are {len(notes_bytes)} bytes, exceeding {self.max_bytes}-byte limit",
            )

        if self.intake_paused:
            return _reject(
                "intake_paused",
                "Public intake is currently paused; practice runs locally without submission",
            )

        try:
            _scan_text_safety(notes, context="notes", reject_forged=True)
            _scan_text_safety(raw_body, context="raw_body", reject_forged=True)
            payload = parse_strict_json(raw_body, max_bytes=self.max_bytes)
        except IntakeValidationError as exc:
            return _reject(exc.code, exc.message)

        if not isinstance(payload, dict):
            return _reject("invalid_envelope", "Submission payload must be a JSON object")

        # Check forged/forbidden keys first so errors explicitly name spoofing attempts.
        for key in payload.keys():
            if key.strip().lower() in FORGED_OR_FORBIDDEN_KEYS:
                return _reject(
                    "forbidden_key",
                    f"Forbidden or forged field {key!r} rejected in submission envelope",
                )
        unknown_keys = sorted(set(payload.keys()) - ALLOWED_ENVELOPE_KEYS)
        if unknown_keys:
            return _reject(
                "unknown_field",
                f"Unknown top-level field(s) rejected: {', '.join(unknown_keys)}",
            )

        race_id = payload.get("race_id")
        if not isinstance(race_id, str) or not _RACE_ID_RE.fullmatch(race_id):
            return _reject("invalid_race_id", "race_id must match ^[A-Z0-9][A-Z0-9_-]{1,31}$")

        spec_version = payload.get("spec_version")
        if isinstance(spec_version, bool) or not isinstance(spec_version, int) or spec_version < 1:
            return _reject("invalid_spec_version", "spec_version must be a positive integer", race_id=race_id)

        gate = self._race_gates.get(race_id)
        if gate is None:
            return _reject(
                "unknown_race",
                f"Race {race_id!r} is not registered for intake",
                race_id=race_id,
                spec_version=spec_version,
            )
        if not gate.is_accepting_intake():
            return _reject(
                "race_not_open",
                f"Race {race_id!r} is {gate.publication}/{gate.status} and does not accept submissions",
                race_id=race_id,
                spec_version=spec_version,
            )
        if gate.spec_version != spec_version:
            return _reject(
                "spec_version_mismatch",
                f"Race {race_id!r} requires spec_version {gate.spec_version}, got {spec_version}",
                race_id=race_id,
                spec_version=spec_version,
            )

        parent_id = payload.get("parent_id")
        if parent_id is not None and (not isinstance(parent_id, str) or not _ENTRY_ID_RE.fullmatch(parent_id)):
            return _reject("invalid_parent_id", "parent_id must be null or a valid entry ID", race_id=race_id, spec_version=spec_version)

        search_batch_id = payload.get("search_batch_id")
        if search_batch_id is not None and (not isinstance(search_batch_id, str) or not _BATCH_ID_RE.fullmatch(search_batch_id)):
            return _reject("invalid_batch_id", "search_batch_id must be null or a bounded identifier", race_id=race_id, spec_version=spec_version)

        requested_slot = payload.get("requested_slot")
        if requested_slot is not None and (isinstance(requested_slot, bool) or not isinstance(requested_slot, int) or requested_slot < 1):
            return _reject("invalid_slot", "requested_slot must be null or a positive integer", race_id=race_id, spec_version=spec_version)

        request_new_slot = payload.get("request_new_slot", False)
        if not isinstance(request_new_slot, bool):
            return _reject("invalid_slot_request", "request_new_slot must be a boolean", race_id=race_id, spec_version=spec_version)
        if requested_slot is not None and request_new_slot:
            return _reject("conflicting_slot_request", "Cannot specify both requested_slot and request_new_slot=true", race_id=race_id, spec_version=spec_version)

        raw_mode = payload.get("authorship_mode")
        if raw_mode is None:
            authorship_mode = "agent" if (requested_slot is not None or request_new_slot) else "human"
        elif isinstance(raw_mode, str) and raw_mode in ("human", "ai_assisted", "agent"):
            authorship_mode = raw_mode
        else:
            return _reject("invalid_authorship_mode", "authorship_mode must be 'human', 'ai_assisted', or 'agent'", race_id=race_id, spec_version=spec_version)
        if authorship_mode in ("human", "ai_assisted") and (requested_slot is not None or request_new_slot):
            return _reject("slot_requires_agent_mode", "Agent slot requests apply only when authorship_mode is 'agent'", race_id=race_id, spec_version=spec_version)

        if require_consent_fields:
            if payload.get("contribution_consent") is not True:
                return _reject("missing_license_consent", "Explicit Apache-2.0 contribution consent is required", race_id=race_id, spec_version=spec_version)
            if payload.get("unpaid_ack") is not True:
                return _reject("missing_unpaid_ack", "Explicit unpaid-participation acknowledgement is required", race_id=race_id, spec_version=spec_version)
        else:
            for flag in ("contribution_consent", "unpaid_ack"):
                if flag in payload and not isinstance(payload[flag], bool):
                    return _reject("invalid_consent_flag", f"{flag} must be a boolean", race_id=race_id, spec_version=spec_version)

        plan = payload.get("plan")
        if not isinstance(plan, dict) or not plan:
            return _reject("invalid_plan", "plan must be a non-empty JSON object", race_id=race_id, spec_version=spec_version)

        try:
            _scan_json_values(plan, path="plan")
        except IntakeValidationError as exc:
            return _reject(exc.code, exc.message, race_id=race_id, spec_version=spec_version)

        canon_plan = canonical_json(plan)
        canon_plan_sha = sha256_text(canon_plan)
        if self.deduplicate_plans:
            prior_sub = self._seen_plans.get((race_id, spec_version, canon_plan_sha))
            if prior_sub is not None:
                return _reject(
                    "duplicate_plan",
                    f"Canonical plan {canon_plan_sha[:12]} was already submitted as {prior_sub}",
                    race_id=race_id,
                    spec_version=spec_version,
                )

        return self._record(
            FrozenSubmission(
                submission_id=sub_id,
                issue_number=issue_number,
                author_id=norm_author_id,
                handle=clean_handle,
                revision_utc=norm_rev,
                content_sha256=content_sha256,
                accepted_for_review=True,
                race_id=race_id,
                spec_version=spec_version,
                parent_id=parent_id,
                search_batch_id=search_batch_id,
                requested_slot=requested_slot,
                request_new_slot=request_new_slot,
                authorship_mode=authorship_mode,
                canonical_plan_json=canon_plan,
                canonical_plan_sha256=canon_plan_sha,
                supersedes_submission_id=supersedes,
            )
        )

    def process_sbean_issue(
        self,
        *,
        issue_number: int,
        author_id: int | str,
        handle: str,
        revision_utc: str,
        raw_sbean: str,
        notes: str = "",
        search_batch_id: str | None = None,
        requested_slot: int | None = None,
        request_new_slot: bool = False,
        authorship_mode: str | None = None,
        require_consent_fields: bool = False,
        contribution_consent: bool = False,
        unpaid_ack: bool = False,
    ) -> FrozenSubmission:
        """Freeze and validate a Safe Bean v1 (.sbean bean/cbean) issue submission.

        Delegates syntactic and static safety checks to ``checkers.bean.sbean.validate_sbean``
        (fail closed if unavailable) while enforcing intake byte/line caps, BOM/NUL rejection,
        closed-race gates, raw-extension blocking, forged-identity blocking, and immutable
        revision history. Raw ``.bean``, ``.cbean``, ``.gbean``, ``.lean``, and ``.cu``
        files remain strictly rejected.
        """
        if isinstance(issue_number, bool) or not isinstance(issue_number, int) or issue_number < 1:
            raise IntakeValidationError("invalid_issue_number", "issue_number must be a positive int")
        try:
            norm_author_id = normalize_owner_id(author_id)
            clean_handle = validate_handle(handle)
        except IdentityError as exc:
            raise IntakeValidationError("invalid_metadata", str(exc)) from exc
        norm_rev = _normalize_utc(revision_utc)

        if not isinstance(raw_sbean, str):
            raise IntakeValidationError("invalid_body", "raw_sbean must be a string")
        if not isinstance(notes, str):
            raise IntakeValidationError("invalid_notes", "notes must be a string")

        content_sha256 = sha256_text(raw_sbean)
        sub_id = self._make_submission_id(issue_number, norm_rev, content_sha256)
        prior_list = self._by_issue.get(issue_number, [])
        supersedes = prior_list[-1].submission_id if prior_list else None

        def _reject(
            code: str,
            reason: str,
            *,
            race_id: str | None = None,
            spec_version: int | None = None,
            sbean_kind: str | None = None,
        ) -> FrozenSubmission:
            return self._record(
                FrozenSubmission(
                    submission_id=sub_id,
                    issue_number=issue_number,
                    author_id=norm_author_id,
                    handle=clean_handle,
                    revision_utc=norm_rev,
                    content_sha256=content_sha256,
                    accepted_for_review=False,
                    submission_format="sbean",
                    sbean_kind=sbean_kind,
                    race_id=race_id,
                    spec_version=spec_version,
                    supersedes_submission_id=supersedes,
                    rejection_code=code,
                    rejection_reason=reason,
                )
            )

        if (issue_number, content_sha256) in self._seen_issue_digests:
            return _reject(
                "duplicate_revision",
                f"Issue #{issue_number} revision with digest {content_sha256[:12]} was already processed",
            )

        raw_bytes = raw_sbean.encode("utf-8")
        if len(raw_bytes) > MAX_SBEAN_BYTES:
            return _reject(
                "payload_too_large",
                f".sbean payload is {len(raw_bytes)} bytes, exceeding {MAX_SBEAN_BYTES}-byte limit",
            )
        if raw_sbean.startswith("\ufeff") or raw_bytes.startswith(b"\xef\xbb\xbf"):
            return _reject("forbidden_bom", "UTF-8 BOM is forbidden in .sbean submissions")
        if "\x00" in raw_sbean:
            return _reject("control_char", "Null bytes are forbidden in .sbean submissions")
        if len(raw_sbean.splitlines()) > MAX_SBEAN_LINES:
            return _reject(
                "too_many_lines",
                f".sbean payload exceeds {MAX_SBEAN_LINES}-line limit",
            )
        if len(notes.encode("utf-8")) > self.max_bytes:
            return _reject(
                "notes_too_large",
                f"Issue notes exceed {self.max_bytes}-byte limit",
            )

        if self.intake_paused:
            return _reject(
                "intake_paused",
                "Public intake is currently paused; all 144 families remain drafts",
            )

        try:
            _scan_text_safety(notes, context="notes", reject_forged=True)
        except IntakeValidationError as exc:
            return _reject(exc.code, exc.message)

        if _EXT_PATTERN.search(raw_sbean):
            return _reject(
                "forbidden_extension",
                "Raw executable/source/artifact file reference (.bean/.cbean/.gbean/.lean/.cu/etc.) rejected in .sbean",
            )
        if _FORGED_TEXT_RE.search(raw_sbean):
            return _reject(
                "forged_identity_or_verdict",
                "Forged author, role, agent name, owner transfer, or verdict claim detected in .sbean",
            )

        if search_batch_id is not None and (
            not isinstance(search_batch_id, str) or not _BATCH_ID_RE.fullmatch(search_batch_id)
        ):
            return _reject("invalid_batch_id", "search_batch_id must be null or a bounded identifier")
        if requested_slot is not None and (
            isinstance(requested_slot, bool) or not isinstance(requested_slot, int) or requested_slot < 1
        ):
            return _reject("invalid_slot", "requested_slot must be null or a positive integer")
        if not isinstance(request_new_slot, bool):
            return _reject("invalid_slot_request", "request_new_slot must be a boolean")
        if requested_slot is not None and request_new_slot:
            return _reject(
                "conflicting_slot_request",
                "Cannot specify both requested_slot and request_new_slot=true",
            )
        if authorship_mode is None:
            resolved_mode = "agent" if (requested_slot is not None or request_new_slot) else "human"
        elif isinstance(authorship_mode, str) and authorship_mode in ("human", "ai_assisted", "agent"):
            resolved_mode = authorship_mode
        else:
            return _reject(
                "invalid_authorship_mode",
                "authorship_mode must be 'human', 'ai_assisted', or 'agent'",
            )
        if resolved_mode in ("human", "ai_assisted") and (requested_slot is not None or request_new_slot):
            return _reject(
                "slot_requires_agent_mode",
                "Agent slot requests apply only when authorship_mode is 'agent'",
            )
        if require_consent_fields:
            if contribution_consent is not True:
                return _reject(
                    "missing_license_consent",
                    "Explicit Apache-2.0 contribution consent is required",
                )
            if unpaid_ack is not True:
                return _reject(
                    "missing_unpaid_ack",
                    "Explicit unpaid-participation acknowledgement is required",
                )

        # Lazy import so intake stays clean and fails closed if validator is missing.
        try:
            from checkers.bean.sbean import validate_sbean  # type: ignore[import-not-found]
        except ImportError:
            return _reject(
                "sbean_validator_unavailable",
                "checkers.bean.sbean.validate_sbean is unavailable; failing closed",
            )

        try:
            result = validate_sbean(raw_sbean)
        except Exception as exc:
            return _reject("sbean_validation_error", f".sbean validation failed: {exc}")

        # Support authoritative SBeanValidationResult dataclass directly (valid/reason/sha256).
        if isinstance(result, dict):
            ok = result.get("valid") is True
            reason_msg = str(result.get("reason") or "Invalid .sbean payload")
            sbean_kind = result.get("kind")
            race_id = result.get("race")
            spec_version = result.get("spec_version")
            parent_raw = result.get("parent")
            canon_sha = result.get("sha256")
            proof_verified = result.get("proof_verified") is True
        else:
            ok = getattr(result, "valid", False) is True
            reason_msg = str(getattr(result, "reason", None) or "Invalid .sbean payload")
            sbean_kind = getattr(result, "kind", None)
            race_id = getattr(result, "race", None)
            spec_version = getattr(result, "spec_version", None)
            parent_raw = getattr(result, "parent", None)
            canon_sha = getattr(result, "sha256", None)
            proof_verified = getattr(result, "proof_verified", False) is True

        # Static validation can NEVER assert a proof or record!
        if proof_verified:
            return _reject("forged_proof_flag", "Static .sbean validator must not assert proof_verified=True")

        if not ok:
            return _reject(
                "invalid_sbean",
                reason_msg,
                race_id=race_id if isinstance(race_id, str) else None,
                spec_version=spec_version if isinstance(spec_version, int) and not isinstance(spec_version, bool) else None,
                sbean_kind=sbean_kind if isinstance(sbean_kind, str) else None,
            )

        if sbean_kind not in ("bean", "cbean"):
            return _reject("invalid_sbean_kind", f"Unsupported .sbean kind: {sbean_kind!r}")
        if not isinstance(race_id, str) or not _RACE_ID_RE.fullmatch(race_id):
            return _reject("invalid_race_id", "race_id must match ^[A-Z0-9][A-Z0-9_-]{1,31}$", sbean_kind=sbean_kind)
        if isinstance(spec_version, bool) or not isinstance(spec_version, int) or spec_version < 1:
            return _reject("invalid_spec_version", "spec_version must be a positive integer", race_id=race_id, sbean_kind=sbean_kind)

        gate = self._race_gates.get(race_id)
        if gate is None:
            return _reject(
                "unknown_race",
                f"Race {race_id!r} is not registered for intake",
                race_id=race_id,
                spec_version=spec_version,
                sbean_kind=sbean_kind,
            )
        if not gate.is_accepting_intake():
            return _reject(
                "race_not_open",
                f"Race {race_id!r} is {gate.publication}/{gate.status} and does not accept submissions",
                race_id=race_id,
                spec_version=spec_version,
                sbean_kind=sbean_kind,
            )
        if gate.spec_version != spec_version:
            return _reject(
                "spec_version_mismatch",
                f"Race {race_id!r} requires spec_version {gate.spec_version}, got {spec_version}",
                race_id=race_id,
                spec_version=spec_version,
                sbean_kind=sbean_kind,
            )

        parent_id: str | None
        if parent_raw in (None, "", "none"):
            parent_id = None
        elif isinstance(parent_raw, str) and _ENTRY_ID_RE.fullmatch(parent_raw):
            parent_id = parent_raw
        else:
            return _reject(
                "invalid_parent_id",
                "parent must be 'none' or a valid entry ID",
                race_id=race_id,
                spec_version=spec_version,
                sbean_kind=sbean_kind,
            )

        normalized_sbean = raw_sbean.replace("\r\n", "\n").replace("\r", "\n")
        plan_sha = (
            canon_sha
            if isinstance(canon_sha, str) and re.fullmatch(r"[0-9a-f]{64}", canon_sha)
            else sha256_text(normalized_sbean)
        )
        if self.deduplicate_plans:
            prior_sub = self._seen_plans.get((race_id, spec_version, plan_sha))
            if prior_sub is not None:
                return _reject(
                    "duplicate_plan",
                    f"Canonical .sbean plan {plan_sha[:12]} was already submitted as {prior_sub}",
                    race_id=race_id,
                    spec_version=spec_version,
                    sbean_kind=sbean_kind,
                )

        return self._record(
            FrozenSubmission(
                submission_id=sub_id,
                issue_number=issue_number,
                author_id=norm_author_id,
                handle=clean_handle,
                revision_utc=norm_rev,
                content_sha256=content_sha256,
                accepted_for_review=True,
                submission_format="sbean",
                sbean_kind=sbean_kind,
                race_id=race_id,
                spec_version=spec_version,
                parent_id=parent_id,
                search_batch_id=search_batch_id,
                requested_slot=requested_slot,
                request_new_slot=request_new_slot,
                authorship_mode=resolved_mode,
                canonical_plan_json=normalized_sbean,
                canonical_plan_sha256=plan_sha,
                supersedes_submission_id=supersedes,
            )
        )

    def screen_comment_revision(
        self,
        *,
        issue_number: int,
        comment_id: int,
        author_id: int | str,
        handle: str,
        revision_utc: str,
        raw_text: str,
    ) -> CommentScreeningResult:
        """Screen an edited/new comment as an independent untrusted revision.

        Comments never alter existing plan decisions or enter agent prompts.
        """
        norm_author_id = normalize_owner_id(author_id)
        clean_handle = validate_handle(handle)
        norm_rev = _normalize_utc(revision_utc)
        digest = sha256_text(raw_text)

        raw_bytes = raw_text.encode("utf-8")
        if len(raw_bytes) > self.max_bytes:
            res = CommentScreeningResult(
                issue_number=issue_number,
                comment_id=comment_id,
                author_id=norm_author_id,
                handle=clean_handle,
                revision_utc=norm_rev,
                content_sha256=digest,
                safe_for_manual_review=False,
                rejection_code="payload_too_large",
                rejection_reason=f"Comment is {len(raw_bytes)} bytes, exceeding {self.max_bytes}-byte limit",
            )
            self._comment_revisions.append(res)
            return res

        try:
            _scan_text_safety(raw_text, context="comment", reject_forged=True)
        except IntakeValidationError as exc:
            res = CommentScreeningResult(
                issue_number=issue_number,
                comment_id=comment_id,
                author_id=norm_author_id,
                handle=clean_handle,
                revision_utc=norm_rev,
                content_sha256=digest,
                safe_for_manual_review=False,
                rejection_code=exc.code,
                rejection_reason=exc.message,
            )
            self._comment_revisions.append(res)
            return res

        res = CommentScreeningResult(
            issue_number=issue_number,
            comment_id=comment_id,
            author_id=norm_author_id,
            handle=clean_handle,
            revision_utc=norm_rev,
            content_sha256=digest,
            safe_for_manual_review=True,
        )
        self._comment_revisions.append(res)
        return res
