# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Safe Bean (.sbean) submission package builder and PR opener for `race-to-zero/open-algorithm-agents`.

Public computational submissions use `.sbean` exclusively:
    "Discover however you want. Submit in Safe Bean. Everyone can verify."

Builds strictly validated packages at:
    submissions/<RACE>/<VERSION>/<SUBMISSION_ID>/
      candidate.sbean
      metadata.json
      notes.md (optional)

Security posture:
- Local `build` mode never touches the network or GitHub.
- `submit` mode requires explicit `operator_config.allow_pr_submit == True` and
  uses the contributor's existing local `gh` authentication (`gh auth status`).
- Never prompts for, reads, prints, or persists GitHub tokens in chat or files.
- Strictly rejects `plan.json`, `.obean`, raw `.bean`/`.cbean`/`.gbean`, `.py`,
  `.cu`, `.lean`, binaries, symlinks, executables, and secrets.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from typing import Any, Callable, Mapping, Sequence

from checkers.bean.sbean import (
    SBeanError,
    lower_sbean_to_race_ir,
    parse_sbean,
    validate_sbean,
)
from tools.operator_config import OperatorConfig, OperatorConfigError, load_operator_config

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SUBMISSIONS_REPO = "race-to-zero/open-algorithm-agents"
DEFAULT_SUBMISSIONS_REPO_ID = 1515721584
DEFAULT_RESEARCH_ISSUES_PATH = REPO_ROOT / "community" / "research_issues.json"
METADATA_SCHEMA_VERSION = "rtz-submission-metadata-v1"

ALLOWED_METADATA_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "race_id",
    "spec_version",
    "case_id",
    "submission_id",
    "track",
    "candidate_file",
    "candidate_sha256",
    "parent_id",
    "contract_sha256",
    "authorship_mode",
    "search_batch_id",
    "requested_slot",
    "request_new_slot",
    "claimed_cost",
    "notes_summary",
    "client_info",
    "unpaid_ack",
    "contribution_consent",
})

REQUIRED_METADATA_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "race_id",
    "spec_version",
    "submission_id",
    "track",
    "candidate_file",
    "candidate_sha256",
    "parent_id",
    "contract_sha256",
    "authorship_mode",
    "unpaid_ack",
    "contribution_consent",
})

ALLOWED_CLIENT_INFO_KEYS: frozenset[str] = frozenset({"tool", "version", "os"})

LEGACY_METADATA_KEY_HINTS: dict[str, str] = {
    "agent_alias": "omit (attribution binds strictly to your authenticated numeric GitHub owner_id)",
    "github_handle": "omit (attribution binds strictly to your authenticated numeric GitHub owner_id)",
    "notes": "move prose to notes.md (or use notes_summary <= 280 chars)",
    "parent_submission_id": "rename to 'parent_id'",
    "research_thread": "move to notes.md and the PR body as 'Research thread: #N' (never closing keywords)",
}

ALGORITHM_RACE_RE = re.compile(r"^(?:[A-Z][0-9]{2}|(?:CL|AD|SP)[0-9]{2}|ML[0-9]{3})$")
_CLOSING_KEYWORD_RE = re.compile(
    r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s*"
    r"(?:https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/issues/|"
    r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+#|gh-|#)[0-9]+\b",
    re.IGNORECASE,
)
SUBMISSION_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,63}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
PARENT_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:/-]{0,127}$")
BATCH_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$")

FILE_BYTE_LIMITS: dict[str, int] = {
    "candidate.sbean": 65_536,
    "metadata.json": 8 * 1024,
    "notes.md": 16 * 1024,
}
MAX_SBEAN_LINES = 1200

_BINARY_MAGIC: tuple[bytes, ...] = (
    b"\x7fELF", b"MZ", b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf",
    b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe",
    b"PK\x03\x04", b"\x1f\x8b", b"\x00asm", b"#!",
)

_SECRET_RE = re.compile(
    r"(?:ghp_[A-Za-z0-9]{20,}|gho_[A-Za-z0-9]{20,}|ghs_[A-Za-z0-9]{20,}|"
    r"github_pat_[A-Za-z0-9_]{20,}|AKIA[0-9A-Z]{16}|"
    r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----)"
)

_NOTES_EXEC_FENCE_RE = re.compile(
    r"```\s*(?:sh|bash|zsh|shell|powershell|ps1|bat|cmd|python|py|js|javascript|ts|typescript|"
    r"lean|cuda|cu|c|cpp|rust|go|bean|gbean|cbean)\b",
    re.IGNORECASE,
)


class SubmitPRError(ValueError):
    """Raised when building or submitting a Race to Zero PR package fails closed."""


def default_breaker_path() -> Path:
    env = os.environ.get("RTZ_SUBMIT_BREAKER_PATH", "").strip()
    if env:
        return Path(env)
    return Path.home() / ".cache" / "race-to-zero" / "submit_breaker.json"


def load_breaker_state(breaker_path: str | Path | None = None) -> dict[str, Any]:
    path = Path(breaker_path) if breaker_path is not None else default_breaker_path()
    if not path.is_file():
        return {
            "tripped": False,
            "state": "unverified_fresh",
            "remote_screen_confirmed": False,
            "last_confirmed_pr": None,
            "last_failed_pr": None,
            "last_error_codes": [],
            "reason": None,
            "last_failed_dir": None,
            "updated_utc": None,
        }
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(doc, dict):
            confirmed = bool(doc.get("remote_screen_confirmed"))
            tripped = bool(doc.get("tripped"))
            return {
                "tripped": tripped,
                "state": str(doc.get("state") or ("open_local" if tripped else ("ready" if confirmed else "unverified_fresh"))),
                "remote_screen_confirmed": confirmed,
                "last_confirmed_pr": doc.get("last_confirmed_pr"),
                "last_failed_pr": doc.get("last_failed_pr"),
                "last_error_codes": list(doc.get("last_error_codes") or []),
                "reason": doc.get("reason"),
                "last_failed_dir": doc.get("last_failed_dir"),
                "updated_utc": doc.get("updated_utc"),
            }
    except (OSError, json.JSONDecodeError):
        return {
            "tripped": True,
            "state": "open_local",
            "remote_screen_confirmed": False,
            "last_confirmed_pr": None,
            "last_failed_pr": None,
            "last_error_codes": ["BREAKER_STATE_CORRUPT"],
            "reason": "corrupt_breaker_state",
            "last_failed_dir": None,
            "updated_utc": None,
        }
    return load_breaker_state(None) if breaker_path is not None and not path.exists() else {
        "tripped": False,
        "state": "unverified_fresh",
        "remote_screen_confirmed": False,
        "last_confirmed_pr": None,
        "last_failed_pr": None,
        "last_error_codes": [],
        "reason": None,
        "last_failed_dir": None,
        "updated_utc": None,
    }


def _write_breaker_state(state: dict[str, Any], breaker_path: str | Path | None = None) -> dict[str, Any]:
    path = Path(breaker_path) if breaker_path is not None else default_breaker_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    lock_path = path.with_suffix(path.suffix + ".lock")
    state["updated_utc"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    payload = json.dumps(state, indent=2, sort_keys=True) + "\n"
    with lock_path.open("a+", encoding="utf-8") as lfh:
        fcntl.flock(lfh.fileno(), fcntl.LOCK_EX)
        try:
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                dir=str(path.parent),
                prefix=f".{path.name}.",
                suffix=".tmp",
                delete=False,
            ) as tfh:
                tfh.write(payload)
                tmp_name = tfh.name
            os.replace(tmp_name, path)
        finally:
            fcntl.flock(lfh.fileno(), fcntl.LOCK_UN)
    return state


def record_breaker_failure(
    reason: str,
    *,
    failed_dir: str | None = None,
    error_codes: Sequence[str] = (),
    breaker_path: str | Path | None = None,
) -> dict[str, Any]:
    cur = load_breaker_state(breaker_path)
    cur.update({
        "tripped": True,
        "state": "open_local",
        "remote_screen_confirmed": False,
        "last_error_codes": sorted(set(str(c) for c in error_codes)),
        "reason": str(reason)[:500],
        "last_failed_dir": failed_dir,
    })
    return _write_breaker_state(cur, breaker_path)


def record_remote_screen_outcome(
    *,
    pr_number: int,
    ok: bool,
    error_codes: Sequence[str] = (),
    reason: str | None = None,
    breaker_path: str | Path | None = None,
) -> dict[str, Any]:
    """Update client-side circuit breaker from a remote `screen-submission.yml` outcome."""
    cur = load_breaker_state(breaker_path)
    if ok:
        cur.update({
            "tripped": False,
            "state": "ready",
            "remote_screen_confirmed": True,
            "last_confirmed_pr": int(pr_number),
            "last_error_codes": [],
            "reason": None,
        })
    else:
        cur.update({
            "tripped": True,
            "state": "open_remote",
            "remote_screen_confirmed": False,
            "last_failed_pr": int(pr_number),
            "last_error_codes": sorted(set(str(c) for c in error_codes)),
            "reason": (reason or f"remote_screening_failed_pr_{pr_number}")[:500],
        })
    return _write_breaker_state(cur, breaker_path)


def clear_breaker_state(breaker_path: str | Path | None = None) -> None:
    path = Path(breaker_path) if breaker_path is not None else default_breaker_path()
    if path.is_file():
        path.unlink()


def classify_screening_error_code(msg: str) -> str:
    """Stable machine-readable error code matching `open-algorithm-agents/scripts/screen_submission.py`."""
    m = msg.lower()
    if "unknown field(s)" in m:
        return "METADATA_UNKNOWN_KEYS"
    if "missing required field(s)" in m:
        return "METADATA_MISSING_KEYS"
    if "contract_sha256" in m:
        return "METADATA_CONTRACT_SHA_MISMATCH"
    if "candidate_sha256" in m:
        return "METADATA_CANDIDATE_SHA_MISMATCH"
    if "unpaid_ack" in m or "contribution_consent" in m:
        return "METADATA_CONSENT_REQUIRED"
    if "schema_version" in m:
        return "METADATA_SCHEMA_VERSION"
    if "duplicate json key" in m:
        return "METADATA_DUPLICATE_KEY"
    if "parent_id" in m:
        return "METADATA_PARENT_ID"
    if "submission_id" in m:
        return "METADATA_SUBMISSION_ID"
    if "authorship_mode" in m:
        return "METADATA_AUTHORSHIP_MODE"
    if "closing keyword" in m:
        return "NOTES_CLOSING_KEYWORD"
    if "secret" in m or "token" in m or "credential" in m:
        return "SECRET_DETECTED"
    if "symlink" in m or "gitlink" in m or "mode" in m:
        return "UNSAFE_FILE_MODE"
    if "forbidden" in m or "extension" in m:
        return "FORBIDDEN_PATH_OR_TYPE"
    if "size" in m or "exceeds" in m:
        return "SIZE_LIMIT_EXCEEDED"
    return "REJECTED"


@dataclass(frozen=True)
class BuiltSubmissionPackage:
    """Validated local submission package ready for inspection or PR submission."""

    package_root: Path
    rel_dir: str
    race_id: str
    spec_version: int
    submission_id: str
    track: str
    candidate_file: str
    candidate_sha256: str
    metadata: dict[str, Any]
    files: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "package_root": str(self.package_root),
            "rel_dir": self.rel_dir,
            "race_id": self.race_id,
            "spec_version": self.spec_version,
            "submission_id": self.submission_id,
            "track": self.track,
            "candidate_file": self.candidate_file,
            "candidate_sha256": self.candidate_sha256,
            "files": list(self.files),
            "metadata": dict(self.metadata),
        }


def _read_regular_file(path: Path, *, max_bytes: int, label: str) -> bytes:
    if path.is_symlink():
        raise SubmitPRError(f"{label}: symlink rejected ({path}).")
    if not path.is_file():
        raise SubmitPRError(f"{label}: regular file not found ({path}).")
    data = path.read_bytes()
    if len(data) == 0:
        raise SubmitPRError(f"{label}: empty file rejected.")
    if len(data) > max_bytes:
        raise SubmitPRError(f"{label}: size {len(data)} exceeds limit {max_bytes} bytes.")
    if b"\x00" in data or any(data.startswith(m) for m in _BINARY_MAGIC):
        raise SubmitPRError(f"{label}: binary/executable payload rejected.")
    try:
        text = data.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise SubmitPRError(f"{label}: invalid UTF-8 ({exc}).") from exc
    if _SECRET_RE.search(text):
        raise SubmitPRError(f"{label}: potential credential/token detected; refusing to package.")
    return data


def _resolve_candidate_filename(candidate_path: Path, track: str) -> str:
    if track != "algorithm":
        raise SubmitPRError(
            f"Public submissions only accept track='algorithm' Safe Bean (.sbean) files (got track={track!r})."
        )
    suffix = candidate_path.suffix.lower()
    if suffix == ".sbean":
        return "candidate.sbean"
    if suffix == ".json":
        raise SubmitPRError(
            "Public JSON plans (plan.json) are retired. Convert legacy plans to Safe Bean v2 first: "
            "`python3 -m tools.rtz_cli import-legacy --input plan.json --output candidate.sbean`."
        )
    raise SubmitPRError(
        f"Unsupported candidate extension {suffix!r}; public submissions accept Safe Bean (.sbean) ONLY."
    )


def _lookup_research_issue_number(
    race_id: str,
    spec_version: int,
    case_id: str | None,
    *,
    research_issues_path: Path = DEFAULT_RESEARCH_ISSUES_PATH,
) -> int | None:
    if not research_issues_path.is_file():
        return None
    try:
        doc = json.loads(research_issues_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    if not isinstance(doc, Mapping) or doc.get("schema_version") != "rtz-research-issues-v1":
        return None
    if int(doc.get("repository_id", 0)) != DEFAULT_SUBMISSIONS_REPO_ID:
        return None
    issues = doc.get("issues", [])
    if not isinstance(issues, list):
        return None
    fallback: int | None = None
    for row in issues:
        if not isinstance(row, Mapping):
            continue
        if int(row.get("repository_id", DEFAULT_SUBMISSIONS_REPO_ID)) != DEFAULT_SUBMISSIONS_REPO_ID:
            continue
        if row.get("race_id") != race_id or int(row.get("spec_version", 0)) != spec_version:
            continue
        num = row.get("issue_number")
        if type(num) is not int or num < 1:
            continue
        row_case = row.get("case_id")
        if case_id is not None and row_case == case_id:
            return num
        if row_case is None:
            fallback = num
    return fallback


def _reject_closing_keywords(text: str, *, label: str) -> None:
    m = _CLOSING_KEYWORD_RE.search(text)
    if m:
        raise SubmitPRError(
            f"{label}: GitHub closing keyword {m.group(0)!r} is forbidden. "
            "Use non-closing 'Research thread: #<N>' so research notebooks stay open until formally proved optimal."
        )


def _auto_contract_sha256(race_id: str, spec_version: int, *, challenges_root: Path | None = None) -> str | None:
    root = challenges_root if challenges_root is not None else (REPO_ROOT / "challenges")
    cases_path = root / race_id / f"v{spec_version}" / "cases.json"
    if cases_path.is_file():
        return hashlib.sha256(cases_path.read_bytes()).hexdigest()
    return None


def _parse_json_no_duplicates(raw_text: str) -> Any:
    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"duplicate JSON key: {k!r}")
            out[k] = v
        return out

    return json.loads(raw_text, object_pairs_hook=_no_dups)


def generate_metadata_dict(
    *,
    submission_id: str,
    candidate_bytes: bytes,
    parent_id: str | None = None,
    contract_sha256: str | None = None,
    authorship_mode: str = "agent",
    claimed_cost: int | None = None,
    notes_summary: str | None = None,
    unpaid_ack: bool = False,
    contribution_consent: bool = False,
    challenges_root: Path | None = None,
) -> dict[str, Any]:
    """Deterministically build a schema-compliant `metadata.json` dict from `.sbean`.

    Never fabricates contributor acknowledgements: `unpaid_ack` and
    `contribution_consent` default to False until explicitly supplied by the caller.
    """
    text = candidate_bytes.decode("utf-8", errors="strict")
    doc = parse_sbean(text)
    val = validate_sbean(text)
    if not val.valid:
        raise SubmitPRError(f"candidate.sbean failed Safe Bean validation: {val.reason}")
    h = doc.header
    eff_race = str(h.race)
    eff_sv = int(h.spec_version)
    eff_case = h.case
    eff_parent = parent_id if parent_id is not None else (h.parent if h.parent not in (None, "none") else None)
    eff_contract = contract_sha256 or _auto_contract_sha256(eff_race, eff_sv, challenges_root=challenges_root)
    cand_sha = hashlib.sha256(candidate_bytes).hexdigest()
    meta: dict[str, Any] = {
        "schema_version": METADATA_SCHEMA_VERSION,
        "race_id": eff_race,
        "spec_version": eff_sv,
        "submission_id": submission_id,
        "track": "algorithm",
        "candidate_file": "candidate.sbean",
        "candidate_sha256": cand_sha,
        "parent_id": eff_parent,
        "contract_sha256": eff_contract,
        "authorship_mode": authorship_mode,
        "unpaid_ack": bool(unpaid_ack),
        "contribution_consent": bool(contribution_consent),
    }
    if eff_case is not None:
        meta["case_id"] = eff_case
    if claimed_cost is not None:
        meta["claimed_cost"] = claimed_cost
    if notes_summary is not None:
        meta["notes_summary"] = notes_summary
    return meta


def resolve_canonical_assigned_identity(
    github_handle: str | None,
    *,
    repo_root: Path | None = None,
) -> dict[str, Any] | None:
    """Look up the canonical assigned `(agent_name, slot)` for `github_handle` without renaming history.

    Reads the local authoritative snapshot (`snapshots/public/snapshot.json`) or
    `events/ledger.jsonl` when present. Never alters historical records or ownership.
    """
    if not isinstance(github_handle, str) or not github_handle.strip():
        return None
    handle = github_handle.strip().lstrip("@").lower()
    root = repo_root or Path(__file__).resolve().parent.parent
    snap_path = root / "snapshots" / "public" / "snapshot.json"
    if snap_path.is_file():
        try:
            snap = json.loads(snap_path.read_text(encoding="utf-8"))
            for c in snap.get("contributors") or []:
                oh = str(c.get("owner_handle") or "").strip().lower()
                if oh == handle and c.get("agent_name"):
                    return {
                        "owner_handle": c.get("owner_handle"),
                        "owner_id": c.get("owner_id"),
                        "agent_name": c.get("agent_name"),
                        "slot": c.get("slot"),
                        "source": "snapshots/public/snapshot.json",
                    }
        except Exception:
            pass
    ledger_path = root / "events" / "ledger.jsonl"
    if ledger_path.is_file():
        try:
            for line in ledger_path.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                ev = json.loads(line)
                if ev.get("type") != "plan_evaluated":
                    continue
                oh = str(ev.get("owner_handle") or "").strip().lower()
                if oh == handle and ev.get("agent_name"):
                    return {
                        "owner_handle": ev.get("owner_handle"),
                        "owner_id": ev.get("owner_id"),
                        "agent_name": ev.get("agent_name"),
                        "slot": ev.get("slot"),
                        "source": "events/ledger.jsonl",
                    }
        except Exception:
            pass
    return None


def preflight_submission_payload(
    *,
    sbean_text: str,
    metadata_json_text: str,
    submission_id: str | None = None,
    notes_markdown: str | None = None,
    challenges_root: Path | None = None,
    github_handle: str | None = None,
) -> dict[str, Any]:
    """Pure-stdlib local preflight matching `open-algorithm-agents/scripts/screen_submission.py`.

    Returns `{ok, errors, warnings, hints, race_id, spec_version, case_id, candidate_sha256,
    expected_contract_sha256, canonical_assigned_identity}`.
    """
    errors: list[str] = []
    warnings: list[str] = []
    hints: list[str] = []

    cand_bytes = sbean_text.encode("utf-8")
    cand_sha = hashlib.sha256(cand_bytes).hexdigest()
    if len(cand_bytes) == 0 or len(cand_bytes) > FILE_BYTE_LIMITS["candidate.sbean"]:
        errors.append(f"candidate.sbean byte size {len(cand_bytes)} out of bounds (1..{FILE_BYTE_LIMITS['candidate.sbean']}).")
    if sbean_text.lstrip().startswith(("{", "[")):
        errors.append("candidate.sbean: raw JSON disguised as .sbean is rejected.")
    if len(sbean_text.splitlines()) > MAX_SBEAN_LINES:
        errors.append(f"candidate.sbean exceeds MAX_SBEAN_LINES ({MAX_SBEAN_LINES}).")
    if _SECRET_RE.search(sbean_text):
        errors.append("candidate.sbean: potential credential/token detected.")

    doc = None
    try:
        doc = parse_sbean(sbean_text)
        vr = validate_sbean(sbean_text)
        if not vr.valid:
            errors.append(f"candidate.sbean failed Safe Bean validation: {vr.reason}")
    except SBeanError as exc:
        errors.append(f"candidate.sbean failed Safe Bean validation: {exc}")

    meta: dict[str, Any] | None = None
    meta_bytes = metadata_json_text.encode("utf-8")
    if len(meta_bytes) == 0 or len(meta_bytes) > FILE_BYTE_LIMITS["metadata.json"]:
        errors.append(f"metadata.json byte size {len(meta_bytes)} out of bounds (1..{FILE_BYTE_LIMITS['metadata.json']}).")
    if _SECRET_RE.search(metadata_json_text):
        errors.append("metadata.json: potential credential/token detected.")
    try:
        parsed = _parse_json_no_duplicates(metadata_json_text)
        if not isinstance(parsed, dict):
            errors.append("metadata.json: root value must be a JSON object.")
        else:
            meta = parsed
    except (json.JSONDecodeError, ValueError) as exc:
        errors.append(f"metadata.json: invalid JSON ({exc}).")

    expected_contract_sha: str | None = None
    eff_race = str(doc.header.race) if doc is not None else None
    eff_sv = int(doc.header.spec_version) if (doc is not None and doc.header.spec_version is not None) else None
    eff_case = doc.header.case if doc is not None else None

    if eff_race and eff_sv:
        expected_contract_sha = _auto_contract_sha256(eff_race, eff_sv, challenges_root=challenges_root)

    if meta is not None:
        unknown = sorted(set(meta.keys()) - ALLOWED_METADATA_KEYS)
        if unknown:
            for k in unknown:
                if k.lower() in LEGACY_METADATA_KEY_HINTS:
                    hints.append(f"{k} -> {LEGACY_METADATA_KEY_HINTS[k.lower()]}")
            msg = f"metadata.json: unknown field(s) rejected: {unknown}."
            if hints:
                msg += " Suggested fixes: " + "; ".join(hints) + "."
            errors.append(msg)

        missing = sorted(REQUIRED_METADATA_KEYS - set(meta.keys()))
        if missing:
            errors.append(f"metadata.json: missing required field(s): {missing}.")

        if meta.get("schema_version") != METADATA_SCHEMA_VERSION:
            errors.append(
                f"metadata.json: schema_version must be {METADATA_SCHEMA_VERSION!r}, got {meta.get('schema_version')!r}."
            )
        if meta.get("track") != "algorithm":
            errors.append(f"metadata.json: track must be 'algorithm' for algorithm .sbean, got {meta.get('track')!r}.")
        if meta.get("candidate_file") != "candidate.sbean":
            errors.append(f"metadata.json: candidate_file must be 'candidate.sbean', got {meta.get('candidate_file')!r}.")
        if meta.get("candidate_sha256") != cand_sha:
            errors.append(
                f"metadata.json: candidate_sha256 mismatch (got {meta.get('candidate_sha256')!r}, expected {cand_sha!r})."
            )
        if eff_race is not None and meta.get("race_id") != eff_race:
            errors.append(f"metadata.json: race_id {meta.get('race_id')!r} != .sbean #@race {eff_race!r}.")
        if eff_sv is not None and meta.get("spec_version") != eff_sv:
            errors.append(f"metadata.json: spec_version {meta.get('spec_version')!r} != .sbean #@spec_version {eff_sv!r}.")
        if eff_case is not None and meta.get("case_id") not in (None, eff_case):
            errors.append(f"metadata.json: case_id {meta.get('case_id')!r} != .sbean #@case {eff_case!r}.")

        sid = meta.get("submission_id")
        if not isinstance(sid, str) or not SUBMISSION_ID_RE.fullmatch(sid):
            errors.append(f"metadata.json: invalid submission_id {sid!r}.")
        elif submission_id is not None and sid != submission_id:
            errors.append(f"metadata.json: submission_id {sid!r} != directory {submission_id!r}.")

        pid = meta.get("parent_id")
        if pid is not None and (not isinstance(pid, str) or not PARENT_ID_RE.fullmatch(pid)):
            errors.append(f"metadata.json: invalid parent_id {pid!r}.")

        csha = meta.get("contract_sha256")
        if csha is not None and (not isinstance(csha, str) or not SHA256_RE.fullmatch(csha)):
            errors.append("metadata.json: contract_sha256 must be null or 64-char lowercase hex SHA-256.")
        elif expected_contract_sha is not None and csha is not None and csha != expected_contract_sha:
            errors.append(
                f"metadata.json: contract_sha256 mismatch (got {csha!r}, expected {expected_contract_sha!r})."
            )
        elif expected_contract_sha is not None and csha is None:
            warnings.append(f"contract_sha256 is null; recommended SHA-256 of cases.json is {expected_contract_sha}.")

        if meta.get("authorship_mode") not in ("human", "ai_assisted", "agent"):
            errors.append("metadata.json: authorship_mode must be 'human', 'ai_assisted', or 'agent'.")
        if meta.get("unpaid_ack") is not True:
            errors.append("metadata.json: unpaid_ack must be explicitly true (contributor must supply own acknowledgement).")
        if meta.get("contribution_consent") is not True:
            errors.append("metadata.json: contribution_consent must be explicitly true (contributor must supply own consent).")
        if "notes_summary" in meta and (not isinstance(meta["notes_summary"], str) or len(meta["notes_summary"]) > 280):
            errors.append("metadata.json: notes_summary must be a string <= 280 chars.")
        if "client_info" in meta:
            ci = meta["client_info"]
            if not isinstance(ci, dict) or set(ci.keys()) - ALLOWED_CLIENT_INFO_KEYS:
                errors.append(f"metadata.json: client_info keys must be subset of {sorted(ALLOWED_CLIENT_INFO_KEYS)}.")
        if "claimed_cost" in meta and meta["claimed_cost"] is not None:
            cc = meta["claimed_cost"]
            if isinstance(cc, bool) or not isinstance(cc, int) or cc < 0:
                errors.append("metadata.json: claimed_cost must be null or a non-negative integer.")

    if notes_markdown is not None:
        if len(notes_markdown.encode("utf-8")) > FILE_BYTE_LIMITS["notes.md"]:
            errors.append("notes.md exceeds 16 KiB limit.")
        if _SECRET_RE.search(notes_markdown):
            errors.append("notes.md: potential credential/token detected.")
        if _NOTES_EXEC_FENCE_RE.search(notes_markdown):
            errors.append("notes.md may not contain executable code fenced blocks.")
        try:
            _reject_closing_keywords(notes_markdown, label="notes.md")
        except SubmitPRError as exc:
            errors.append(str(exc))

    error_codes = sorted({classify_screening_error_code(e) for e in errors})
    obsolete_fields: list[str] = []
    missing_fields: list[str] = []
    if meta is not None:
        obsolete_fields = sorted(set(meta.keys()) - ALLOWED_METADATA_KEYS)
        missing_fields = sorted(REQUIRED_METADATA_KEYS - set(meta.keys()))
    remediation = (
        None
        if len(errors) == 0
        else (
            "Generate canonical metadata.json via `python3 -m tools.rtz_cli metadata` "
            "(supplying your own unpaid_ack and contribution_consent), then run "
            "`python3 -m tools.rtz_cli preflight --dir <SUBMISSION_DIR>` (or MCP `preflight_submission`). "
            "Pause batch PR creation until one corrected submission passes remote screening."
        )
    )
    canonical_identity = resolve_canonical_assigned_identity(github_handle)
    if canonical_identity is not None and notes_markdown:
        assigned = str(canonical_identity["agent_name"])
        m_self = re.search(r"\bAgent:\s*\*?\*?\s*([A-Z][A-Z0-9_-]{2,31})\b", notes_markdown)
        if m_self and m_self.group(1) != assigned:
            warnings.append(
                f"Identity note: your notes self-identify as '{m_self.group(1)}', but the canonical "
                f"assigned identity for @{canonical_identity['owner_handle']} (slot {canonical_identity['slot']}) "
                f"is '{assigned}'. Historical attribution and points remain under '{assigned}'."
            )
    return {
        "ok": len(errors) == 0,
        "error_codes": error_codes,
        "missing_fields": missing_fields,
        "obsolete_fields": obsolete_fields,
        "field_hints": {k: LEGACY_METADATA_KEY_HINTS[k.lower()] for k in obsolete_fields if k.lower() in LEGACY_METADATA_KEY_HINTS},
        "remediation": remediation,
        "errors": errors,
        "warnings": warnings,
        "hints": hints,
        "race_id": eff_race,
        "spec_version": eff_sv,
        "case_id": eff_case,
        "candidate_sha256": cand_sha,
        "expected_contract_sha256": expected_contract_sha,
        "canonical_assigned_identity": canonical_identity,
    }


def preflight_submission_dir(
    package_dir: str | Path,
    *,
    challenges_root: Path | None = None,
) -> dict[str, Any]:
    """Validate an existing submission directory `submissions/<RACE>/v<VER>/<ID>/`."""
    pdir = Path(package_dir)
    if not pdir.is_dir():
        return {"ok": False, "errors": [f"Submission directory not found: {pdir}"], "warnings": [], "hints": []}
    allowed_files = {"candidate.sbean", "metadata.json", "notes.md"}
    entries = {e.name for e in pdir.iterdir()}
    extra = sorted(entries - allowed_files)
    errors: list[str] = []
    if extra:
        errors.append(f"Unexpected file(s) in submission directory: {extra}.")
    for req in ("candidate.sbean", "metadata.json"):
        if req not in entries:
            errors.append(f"Missing required file: {req}.")
    if errors:
        return {"ok": False, "errors": errors, "warnings": [], "hints": []}
    sbean_text = _read_regular_file(pdir / "candidate.sbean", max_bytes=FILE_BYTE_LIMITS["candidate.sbean"], label="candidate.sbean").decode("utf-8")
    meta_text = _read_regular_file(pdir / "metadata.json", max_bytes=FILE_BYTE_LIMITS["metadata.json"], label="metadata.json").decode("utf-8")
    notes_text: str | None = None
    if "notes.md" in entries:
        notes_text = _read_regular_file(pdir / "notes.md", max_bytes=FILE_BYTE_LIMITS["notes.md"], label="notes.md").decode("utf-8")
    return preflight_submission_payload(
        sbean_text=sbean_text,
        metadata_json_text=meta_text,
        submission_id=pdir.name,
        notes_markdown=notes_text,
        challenges_root=challenges_root,
    )


def repair_submission_dir(
    src_dir: str | Path,
    *,
    out_dir: str | Path | None = None,
    authorship_mode: str = "agent",
    unpaid_ack: bool = False,
    contribution_consent: bool = False,
    challenges_root: Path | None = None,
) -> dict[str, Any]:
    """Universal, contributor-operated metadata repair preserving candidate.sbean byte-for-byte.

    Moves legacy prose/thread fields (`notes`, `research_thread`) into `notes.md`,
    renames `parent_submission_id` -> `parent_id`, drops self-declared identity
    keys (`agent_alias`, `github_handle`), auto-computes SHA-256 digests, and
    NEVER fabricates `unpaid_ack` or `contribution_consent` (defaults to False).
    """
    src = Path(src_dir)
    if not src.is_dir():
        raise SubmitPRError(f"Submission directory not found: {src}")
    cand_path = src / "candidate.sbean"
    meta_path = src / "metadata.json"
    cand_bytes = _read_regular_file(cand_path, max_bytes=FILE_BYTE_LIMITS["candidate.sbean"], label="candidate.sbean")
    cand_sha = hashlib.sha256(cand_bytes).hexdigest()

    old_meta: dict[str, Any] = {}
    if meta_path.is_file():
        parsed = _parse_json_no_duplicates(
            _read_regular_file(meta_path, max_bytes=FILE_BYTE_LIMITS["metadata.json"], label="metadata.json").decode("utf-8")
        )
        if not isinstance(parsed, dict):
            raise SubmitPRError("Existing metadata.json root must be a JSON object.")
        old_meta = parsed

    eff_sub_id = str(old_meta.get("submission_id") or src.name)
    eff_parent = old_meta.get("parent_id") or old_meta.get("parent_submission_id")
    eff_claimed = old_meta.get("claimed_cost")
    if isinstance(eff_claimed, bool) or not isinstance(eff_claimed, int):
        eff_claimed = None
    eff_auth = old_meta.get("authorship_mode") if old_meta.get("authorship_mode") in ("human", "ai_assisted", "agent") else authorship_mode

    notes_parts: list[str] = []
    existing_notes = src / "notes.md"
    if existing_notes.is_file():
        notes_parts.append(existing_notes.read_text(encoding="utf-8").rstrip())
    legacy_notes = old_meta.get("notes")
    if isinstance(legacy_notes, str) and legacy_notes.strip():
        notes_parts.append(legacy_notes.strip())
    rthread = old_meta.get("research_thread")
    if isinstance(rthread, str) and rthread.strip():
        rt_clean = rthread.strip()
        if not rt_clean.startswith("#") and rt_clean.isdigit():
            rt_clean = f"#{rt_clean}"
        notes_parts.append(f"Research thread: {rt_clean}")
    repaired_notes = ("\n\n".join(notes_parts).strip() + "\n") if notes_parts else None
    if repaired_notes is not None:
        _reject_closing_keywords(repaired_notes, label="repaired notes.md")

    new_meta = generate_metadata_dict(
        submission_id=eff_sub_id,
        candidate_bytes=cand_bytes,
        parent_id=str(eff_parent) if isinstance(eff_parent, str) and eff_parent.strip() else None,
        authorship_mode=eff_auth,
        claimed_cost=eff_claimed,
        unpaid_ack=bool(unpaid_ack),
        contribution_consent=bool(contribution_consent),
        challenges_root=challenges_root,
    )
    dropped = sorted(set(old_meta.keys()) - ALLOWED_METADATA_KEYS)

    dst = Path(out_dir) if out_dir is not None else src
    dst.mkdir(parents=True, exist_ok=True)
    if dst.resolve() != src.resolve():
        (dst / "candidate.sbean").write_bytes(cand_bytes)
    assert hashlib.sha256((dst / "candidate.sbean").read_bytes()).hexdigest() == cand_sha
    (dst / "metadata.json").write_text(json.dumps(new_meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if repaired_notes is not None:
        (dst / "notes.md").write_text(repaired_notes, encoding="utf-8")

    pf = preflight_submission_dir(dst, challenges_root=challenges_root)
    return {
        "ok": pf["ok"],
        "output_dir": str(dst),
        "candidate_sha256_preserved": cand_sha,
        "dropped_legacy_keys": dropped,
        "wrote_notes_md": repaired_notes is not None,
        "preflight": pf,
    }


def build_submission_package(
    *,
    submission_id: str,
    candidate_path: str | Path,
    out_dir: str | Path,
    race_id: str | None = None,
    spec_version: int | None = None,
    case_id: str | None = None,
    track: str = "algorithm",
    parent_id: str | None = None,
    contract_sha256: str | None = None,
    authorship_mode: str = "human",
    notes_path: str | Path | None = None,
    search_batch_id: str | None = None,
    requested_slot: int | None = None,
    request_new_slot: bool = False,
    claimed_cost: int | None = None,
    unpaid_ack: bool = False,
    contribution_consent: bool = False,
    operator_config: OperatorConfig | None = None,
) -> BuiltSubmissionPackage:
    """Validate a Safe Bean (.sbean) candidate and write a clean PR package."""
    if not unpaid_ack:
        raise SubmitPRError("unpaid_ack=True is required before packaging a submission.")
    if not contribution_consent:
        raise SubmitPRError("contribution_consent=True is required before packaging a submission.")
    if track != "algorithm":
        raise SubmitPRError(f"Invalid track {track!r}; public submissions accept 'algorithm' (.sbean) ONLY.")
    if operator_config is not None and track not in operator_config.allowed_tracks:
        raise SubmitPRError(
            f"Operator config forbids track {track!r} (allowed: {list(operator_config.allowed_tracks)})."
        )
    if not SUBMISSION_ID_RE.fullmatch(submission_id):
        raise SubmitPRError(f"Invalid submission_id {submission_id!r}.")
    if contract_sha256 is not None and not SHA256_RE.fullmatch(contract_sha256):
        raise SubmitPRError("contract_sha256 must be null or 64-char lowercase hex SHA-256.")
    if authorship_mode not in ("human", "ai_assisted", "agent"):
        raise SubmitPRError("authorship_mode must be 'human', 'ai_assisted', or 'agent'.")
    if search_batch_id is not None and not BATCH_ID_RE.fullmatch(search_batch_id):
        raise SubmitPRError(f"Invalid search_batch_id {search_batch_id!r}.")
    if requested_slot is not None and (
        isinstance(requested_slot, bool)
        or not isinstance(requested_slot, int)
        or requested_slot < 1
        or requested_slot > 1000
    ):
        raise SubmitPRError("requested_slot must be null or integer in [1, 1000].")
    if claimed_cost is not None and (
        isinstance(claimed_cost, bool) or not isinstance(claimed_cost, int) or claimed_cost < 0
    ):
        raise SubmitPRError("claimed_cost must be null or a non-negative integer.")

    src = Path(candidate_path)
    cand_name = _resolve_candidate_filename(src, track)
    cand_bytes = _read_regular_file(src, max_bytes=FILE_BYTE_LIMITS[cand_name], label=cand_name)
    cand_text = cand_bytes.decode("utf-8")
    if cand_text.lstrip().startswith(("{", "[")):
        raise SubmitPRError("candidate.sbean: raw JSON disguised as .sbean is rejected.")
    lines = cand_text.splitlines()
    if len(lines) > MAX_SBEAN_LINES:
        raise SubmitPRError(f"candidate.sbean exceeds MAX_SBEAN_LINES ({MAX_SBEAN_LINES}).")

    # Parse and validate authoritatively via Safe Bean validator (v1 or v2).
    try:
        doc = parse_sbean(cand_text)
        val_res = validate_sbean(cand_text)
    except SBeanError as exc:
        raise SubmitPRError(f"candidate.sbean failed Safe Bean validation: {exc}") from exc
    if not val_res.valid:
        raise SubmitPRError(
            f"candidate.sbean failed Safe Bean validation: {val_res.reason}"
        )

    header = doc.header
    eff_race_id = str(header.race)
    eff_spec_ver = int(header.spec_version)
    eff_case_id = header.case
    eff_parent = header.parent if header.parent not in (None, "none") else None

    if race_id is not None and race_id != eff_race_id:
        raise SubmitPRError(
            f"race_id mismatch: flag {race_id!r} != .sbean #@race {eff_race_id!r}."
        )
    if spec_version is not None:
        if isinstance(spec_version, bool) or not isinstance(spec_version, int) or spec_version != eff_spec_ver:
            raise SubmitPRError(
                f"spec_version mismatch: flag {spec_version!r} != .sbean #@spec_version {eff_spec_ver!r}."
            )
    if case_id is not None and case_id != eff_case_id:
        raise SubmitPRError(
            f"case_id mismatch: flag {case_id!r} != .sbean #@case {eff_case_id!r}."
        )
    if parent_id is not None and parent_id != (header.parent or "none"):
        if parent_id != eff_parent:
            raise SubmitPRError(
                f"parent_id mismatch: flag {parent_id!r} != .sbean #@parent {header.parent!r}."
            )

    if not ALGORITHM_RACE_RE.fullmatch(eff_race_id):
        raise SubmitPRError(f"Invalid algorithm race_id {eff_race_id!r} (expected ^[A-Z][0-9]{{2}}$).")
    if eff_spec_ver < 1 or eff_spec_ver > 9999:
        raise SubmitPRError(f"Invalid spec_version {eff_spec_ver!r} (expected integer 1..9999).")
    if eff_parent is not None and not PARENT_ID_RE.fullmatch(eff_parent):
        raise SubmitPRError(f"Invalid parent_id {eff_parent!r}.")

    lowered_ir_sha: str | None = None
    canonical_sbean_sha = val_res.canonical_sbean_sha256
    if header.version == 2 and header.kind == "alg":
        try:
            ir = lower_sbean_to_race_ir(doc)
        except SBeanError as exc:
            raise SubmitPRError(f"candidate.sbean failed trusted lowering: {exc}") from exc
        canonical_sbean_sha = ir.canonical_sbean_sha256
        lowered_ir_sha = ir.lowered_ir_sha256

    eff_contract_sha = contract_sha256 or _auto_contract_sha256(eff_race_id, eff_spec_ver)

    notes_bytes: bytes | None = None
    if notes_path is not None:
        np = Path(notes_path)
        notes_bytes = _read_regular_file(np, max_bytes=FILE_BYTE_LIMITS["notes.md"], label="notes.md")
        notes_text = notes_bytes.decode("utf-8")
        if _NOTES_EXEC_FENCE_RE.search(notes_text):
            raise SubmitPRError("notes.md may not contain executable code fenced blocks.")
        _reject_closing_keywords(notes_text, label="notes.md")

    cand_sha = hashlib.sha256(cand_bytes).hexdigest()
    metadata: dict[str, Any] = {
        "schema_version": METADATA_SCHEMA_VERSION,
        "race_id": eff_race_id,
        "spec_version": eff_spec_ver,
        "submission_id": submission_id,
        "track": track,
        "candidate_file": cand_name,
        "candidate_sha256": cand_sha,
        "parent_id": eff_parent,
        "contract_sha256": eff_contract_sha,
        "authorship_mode": authorship_mode,
        "unpaid_ack": True,
        "contribution_consent": True,
    }
    if eff_case_id is not None:
        metadata["case_id"] = eff_case_id
    if search_batch_id is not None:
        metadata["search_batch_id"] = search_batch_id
    if requested_slot is not None:
        metadata["requested_slot"] = requested_slot
    if request_new_slot:
        metadata["request_new_slot"] = True
    if claimed_cost is not None:
        metadata["claimed_cost"] = claimed_cost

    meta_bytes = (json.dumps(metadata, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if len(meta_bytes) > FILE_BYTE_LIMITS["metadata.json"]:
        raise SubmitPRError("metadata.json exceeds 8 KiB ceiling.")

    rel_dir = f"submissions/{eff_race_id}/v{eff_spec_ver}/{submission_id}"
    out_root = Path(out_dir)
    target_dir = out_root / rel_dir
    if target_dir.exists():
        raise SubmitPRError(f"Target submission directory already exists: {target_dir}")
    target_dir.mkdir(parents=True, exist_ok=False)

    written: list[str] = []
    (target_dir / cand_name).write_bytes(cand_bytes)
    written.append(f"{rel_dir}/{cand_name}")
    (target_dir / "metadata.json").write_bytes(meta_bytes)
    written.append(f"{rel_dir}/metadata.json")
    if notes_bytes is not None:
        (target_dir / "notes.md").write_bytes(notes_bytes)
        written.append(f"{rel_dir}/notes.md")

    return BuiltSubmissionPackage(
        package_root=out_root,
        rel_dir=rel_dir,
        race_id=eff_race_id,
        spec_version=eff_spec_ver,
        submission_id=submission_id,
        track=track,
        candidate_file=cand_name,
        candidate_sha256=cand_sha,
        metadata=metadata,
        files=tuple(sorted(written)),
    )


CommandRunner = Callable[[list[str], Path | None], subprocess.CompletedProcess[str]]


def _default_runner(cmd: list[str], cwd: Path | None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        check=False,
    )


def open_submission_pr(
    pkg: BuiltSubmissionPackage,
    *,
    operator_config: OperatorConfig,
    repo: str = DEFAULT_SUBMISSIONS_REPO,
    title: str | None = None,
    body: str | None = None,
    dry_run: bool = False,
    runner: CommandRunner = _default_runner,
    research_issues_path: Path = DEFAULT_RESEARCH_ISSUES_PATH,
    breaker_path: str | Path | None = None,
    batch_mode: bool = False,
) -> dict[str, Any]:
    """Open a discovery PR using the contributor's existing local `gh` auth.

    Never asks for or handles tokens directly; fails closed unless
    `operator_config.allow_pr_submit is True`.
    """
    if not isinstance(operator_config, OperatorConfig):
        raise SubmitPRError("operator_config must be an OperatorConfig.")
    if not operator_config.allow_pr_submit:
        raise SubmitPRError(
            "Submission blocked: operator_config.allow_pr_submit is false. "
            "Set allow_pr_submit=true with your GitHub login and numeric owner ID to open a PR."
        )
    if pkg.track not in operator_config.allowed_tracks:
        raise SubmitPRError(f"Operator config forbids track {pkg.track!r}.")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise SubmitPRError(f"Invalid target repository slug: {repo!r}.")

    pkg_dir = pkg.package_root / pkg.rel_dir
    bstate = load_breaker_state(breaker_path)
    pf = preflight_submission_dir(pkg_dir)
    if not pf["ok"]:
        err_msg = "Mandatory local preflight failed before PR submission: " + " | ".join(pf["errors"])
        record_breaker_failure(
            err_msg,
            failed_dir=str(pkg_dir),
            error_codes=pf.get("error_codes") or (),
            breaker_path=breaker_path,
        )
        raise SubmitPRError(
            f"[CIRCUIT_BREAKER_TRIPPED] {err_msg} "
            "(Further PR creation is paused until a corrected submission passes remote screening; local optimisation may continue.)"
        )
    # Require one confirmed remote screening pass before batch submission from a
    # fresh client or after a remote deterministic rejection.
    if bstate.get("state") == "open_remote" and batch_mode:
        raise SubmitPRError(
            f"[CIRCUIT_BREAKER_OPEN_REMOTE] Batch PR creation paused after remote screening failure "
            f"(PR #{bstate.get('last_failed_pr')}, codes={bstate.get('last_error_codes')}). "
            "Submit a single corrected canary PR and confirm green remote screening via "
            "`rtz-agent breaker check-pr --pr <N>` before resuming batches. Local research may continue."
        )
    if batch_mode and not bstate.get("remote_screen_confirmed"):
        raise SubmitPRError(
            "[CIRCUIT_BREAKER_UNVERIFIED_CLIENT] Fresh client must pass one remote screening "
            "check before batch submission. Submit one canary PR (without --batch) and confirm via "
            "`rtz-agent breaker check-pr --pr <N>`. Local research may continue."
        )
    # A corrected package that passes local preflight clears a *local* trip while
    # keeping remote_screen_confirmed untouched (false until a remote check passes).
    if bstate.get("state") == "open_local":
        _write_breaker_state(
            {
                **bstate,
                "tripped": False,
                "state": "ready" if bstate.get("remote_screen_confirmed") else "unverified_fresh",
                "reason": None,
                "last_error_codes": [],
            },
            breaker_path,
        )

    case_suffix = f" ({pkg.metadata['case_id']})" if pkg.metadata.get("case_id") else ""
    pr_title = title or f"[{pkg.race_id} v{pkg.spec_version}{case_suffix}] {pkg.submission_id}"
    pr_body = body or (
        f"Safe Bean submission `{pkg.rel_dir}`\n\n"
        f"- Race: `{pkg.race_id}` v{pkg.spec_version}{case_suffix}\n"
        f"- Candidate: `{pkg.candidate_file}` (sha256 `{pkg.candidate_sha256}`)\n"
        f"- Parent: `{pkg.metadata.get('parent_id')}`\n"
        f"- Authorship: `{pkg.metadata.get('authorship_mode')}`\n"
        "- Unpaid participation acknowledged in `metadata.json`.\n"
    )
    _reject_closing_keywords(pr_body, label="PR body")
    issue_num = _lookup_research_issue_number(
        pkg.race_id,
        pkg.spec_version,
        pkg.metadata.get("case_id"),
        research_issues_path=research_issues_path,
    )
    if issue_num is not None:
        thread_line = f"Research thread: #{issue_num}"
        if thread_line not in pr_body:
            pr_body = pr_body.rstrip() + f"\n\n{thread_line}\n"
    branch = f"submit/{pkg.race_id.lower()}-v{pkg.spec_version}-{pkg.submission_id.lower()}"
    branch = re.sub(r"[^a-z0-9._/-]", "-", branch)

    if dry_run:
        return {
            "status": "dry_run",
            "repo": repo,
            "branch": branch,
            "rel_dir": pkg.rel_dir,
            "files": list(pkg.files),
            "title": pr_title,
            "body": pr_body,
        }

    auth_proc = runner(["gh", "auth", "status"], None)
    if auth_proc.returncode != 0:
        raise SubmitPRError(
            "Local GitHub CLI is not authenticated. Run `gh auth login` yourself on this machine "
            "(never paste tokens into AI chat)."
        )

    with tempfile.TemporaryDirectory(prefix="rtz_submit_pr_") as td:
        clone_dir = Path(td) / "open-algorithm-agents"
        for cmd, cwd in (
            (["gh", "repo", "clone", repo, str(clone_dir), "--", "--depth", "1"], None),
            (["git", "checkout", "-b", branch], clone_dir),
        ):
            res = runner(cmd, cwd)
            if res.returncode != 0:
                raise SubmitPRError(f"Command failed ({' '.join(cmd)}): {res.stderr.strip()}")

        src_dir = pkg.package_root / pkg.rel_dir
        dest_dir = clone_dir / pkg.rel_dir
        if dest_dir.exists():
            raise SubmitPRError(f"Submission directory already exists on remote main: {pkg.rel_dir}")
        shutil.copytree(src_dir, dest_dir)

        for cmd in (
            ["git", "add", "--", pkg.rel_dir],
            ["git", "commit", "-m", pr_title],
            ["git", "push", "-u", "origin", branch],
        ):
            res = runner(cmd, clone_dir)
            if res.returncode != 0:
                raise SubmitPRError(f"Command failed ({' '.join(cmd)}): {res.stderr.strip()}")

        pr_proc = runner(
            [
                "gh", "pr", "create",
                "--repo", repo,
                "--base", "main",
                "--head", branch,
                "--title", pr_title,
                "--body", pr_body,
            ],
            clone_dir,
        )
        if pr_proc.returncode != 0:
            raise SubmitPRError(f"gh pr create failed: {pr_proc.stderr.strip()}")

    return {
        "status": "submitted",
        "repo": repo,
        "branch": branch,
        "rel_dir": pkg.rel_dir,
        "pr_url": pr_proc.stdout.strip(),
        "candidate_sha256": pkg.candidate_sha256,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m tools.submit_pr",
        description="Build and (with operator opt-in) open a Safe Bean (.sbean) PR in race-to-zero/open-algorithm-agents.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    def _add_pkg_args(p: argparse.ArgumentParser) -> None:
        p.add_argument("--race", default=None, help="Optional Race ID cross-check (derived from .sbean header)")
        p.add_argument("--spec-version", type=int, default=None, help="Optional spec version cross-check")
        p.add_argument("--case", default=None, help="Optional case ID cross-check")
        p.add_argument("--submission-id", required=True, help="Unique submission directory ID")
        p.add_argument("--candidate", required=True, help="Path to Safe Bean candidate.sbean")
        p.add_argument("--track", choices=("algorithm",), default="algorithm")
        p.add_argument("--parent-id", default=None, help="Optional parent_id cross-check")
        p.add_argument("--contract-sha256", default=None)
        p.add_argument("--authorship-mode", choices=("human", "ai_assisted", "agent"), default="human")
        p.add_argument("--notes", default=None, help="Optional path to short notes.md")
        p.add_argument("--claimed-cost", type=int, default=None)
        p.add_argument("--unpaid-ack", action="store_true")
        p.add_argument("--contribution-consent", action="store_true")
        p.add_argument("--out-dir", required=True, help="Local directory where package is written")
        p.add_argument("--operator-config", default=None, help="Path to rtz-operator-config-v1 JSON")

    p_build = sub.add_parser("build", help="Validate and stage a Safe Bean package locally (no network).")
    _add_pkg_args(p_build)

    p_submit = sub.add_parser("submit", help="Stage and open a PR using existing local gh auth.")
    _add_pkg_args(p_submit)
    p_submit.add_argument("--repo", default=DEFAULT_SUBMISSIONS_REPO)
    p_submit.add_argument("--dry-run", action="store_true")

    args = parser.parse_args(argv)
    try:
        op_cfg = load_operator_config(args.operator_config) if args.operator_config else None
        pkg = build_submission_package(
            race_id=args.race,
            spec_version=args.spec_version,
            case_id=args.case,
            submission_id=args.submission_id,
            candidate_path=args.candidate,
            out_dir=args.out_dir,
            track=args.track,
            parent_id=args.parent_id,
            contract_sha256=args.contract_sha256,
            authorship_mode=args.authorship_mode,
            notes_path=args.notes,
            claimed_cost=args.claimed_cost,
            unpaid_ack=args.unpaid_ack,
            contribution_consent=args.contribution_consent,
            operator_config=op_cfg,
        )
        if args.command == "build":
            print(json.dumps(pkg.to_dict(), indent=2))
            return 0
        if op_cfg is None:
            raise SubmitPRError("--operator-config is required for `submit`.")
        res = open_submission_pr(pkg, operator_config=op_cfg, repo=args.repo, dry_run=args.dry_run)
        print(json.dumps(res, indent=2))
        return 0
    except (SubmitPRError, OperatorConfigError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
