# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Three-role PR-based submission intake pipeline (`Screen -> Verify -> Publish`).

Security invariants:
- Production autonomy stays disabled by default (`AUTONOMOUS_PIPELINE_ENABLED = False`).
  `PublishRole` refuses publication unless `stage_1_2_enabled=True` AND
  `AutonomyConfig.pipeline_enabled=True` AND `AutonomyConfig.publication_enabled=True`.
- Zero contributor code execution: `ScreenRole` strictly validates bounded
  metadata/payloads, paths, modes, symlinks, append-only immutability, duplicate
  JSON keys, self-declared verdicts/identities, and `.obean` track isolation.
- Asymmetric signed receipts only (`Ed25519`, `ML-DSA-65`, or hybrid via
  `transparency.signing`); HMAC/symmetric/unsigned receipts fail closed.
- Strict TOCTOU defense: PR head SHA, candidate SHA-256, race spec version,
  contract SHA-256, and current incumbent are re-checked immediately before merge.
- Concurrent submissions reconcile deterministically by
  `(derived_cost, submitted_at_utc, pr_number, candidate_sha256)`.
- Partial publication failure rolls back committed local state cleanly.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import re
from typing import Any, Callable, Mapping, Sequence

from transparency.cas import CASError, canonical_json_bytes, parse_strict_json_bytes, sha256_bytes
from transparency import signing as t_signing

from .boundaries import BOT_DATA_PUBLISHER, BOT_INTAKE_SCREENER, BOT_VERIFIER_RUNNER
from .flags import AUTONOMOUS_PIPELINE_ENABLED, AutonomyConfig, default_production_config
from .network import validate_asymmetric_scheme
from .reconciler import commit_data_batch_atomically

PR_RECEIPT_DOMAIN = b"rtz-pr-verifier-receipt-v1\n"
PR_RECEIPT_SCHEMA_VERSION = "rtz-pr-verifier-receipt-v1"
METADATA_SCHEMA_VERSION = "rtz-submission-metadata-v1"

ALLOWED_FILENAMES: frozenset[str] = frozenset({
    "candidate.sbean",
    "plan.json",
    "candidate.obean",
    "metadata.json",
    "notes.md",
})
CANDIDATE_FILENAMES: frozenset[str] = frozenset({
    "candidate.sbean",
    "plan.json",
    "candidate.obean",
})
FILE_BYTE_LIMITS: dict[str, int] = {
    "plan.json": 16 * 1024,
    "candidate.sbean": 64 * 1024,
    "candidate.obean": 64 * 1024,
    "metadata.json": 8 * 1024,
    "notes.md": 16 * 1024,
}
MAX_TOTAL_PR_BYTES = 128 * 1024
MAX_PR_FILES = 4
ALGORITHM_RACE_RE = re.compile(r"^(?:[A-Z][0-9]{2}|CL[0-9]{2}|ML[0-9]{3})$")
OPTIMISER_RACE_RE = re.compile(r"^OPT-[A-Z0-9][A-Z0-9-]{0,15}$")
VERSION_SEG_RE = re.compile(r"^v([1-9][0-9]{0,3})$")
SUBMISSION_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,63}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
SHA1_RE = re.compile(r"^[0-9a-f]{40}$")

ALLOWED_METADATA_KEYS: frozenset[str] = frozenset({
    "schema_version", "race_id", "spec_version", "case_id", "submission_id", "track",
    "candidate_file", "candidate_sha256", "parent_id", "contract_sha256",
    "authorship_mode", "search_batch_id", "requested_slot", "request_new_slot",
    "claimed_cost", "notes_summary", "client_info", "unpaid_ack",
    "contribution_consent",
})
REQUIRED_METADATA_KEYS: frozenset[str] = frozenset({
    "schema_version", "race_id", "spec_version", "submission_id", "track",
    "candidate_file", "candidate_sha256", "parent_id", "contract_sha256",
    "authorship_mode", "unpaid_ack", "contribution_consent",
})
FORBIDDEN_KEYS: frozenset[str] = frozenset({
    "author", "author_id", "contributor_user_id", "owner", "owner_id", "owner_handle",
    "handle", "github_id", "user_id", "role", "roles", "is_admin", "is_maintainer",
    "is_reviewer", "is_staff", "agent_name", "agent_id", "assigned_name", "alias",
    "transfer_owner", "transfer_to", "new_owner", "override_author", "spoof",
    "verdict", "decision", "approved", "approved_by", "record_enabled",
    "dispatch_enabled", "points", "reward", "score", "timing", "certificate",
    "proof_receipt", "signature", "signed_by", "receipt",
    "hook", "hooks", "init_hook", "extern", "externs", "callback", "callbacks",
    "cflags", "oracle", "path", "file", "filename", "filepath", "script", "code",
    "kernel", "binary", "executable", "plugin", "tactic", "import", "imports",
    "url", "uri", "command", "cmd", "shell",
})
PROTECTED_PREFIXES: tuple[str, ...] = (
    ".github/", "scripts/", "schemas/", "tests/", "checkers/", "challenges/",
    "security/", "bench/", "tools/", "pipeline/", "worker/", "events/",
    "snapshots/", "transparency/", "CODEOWNERS", "LICENSE", "README.md",
    "AGENTS.md", "CONTRIBUTING.md", "SECURITY.md", "submissions/README.md",
)
BINARY_MAGIC: tuple[bytes, ...] = (
    b"\x7fELF", b"MZ", b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf",
    b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe",
    b"PK\x03\x04", b"\x1f\x8b", b"\x00asm", b"#!",
)


class PRIntakeError(ValueError):
    """Raised on invalid PR intake, receipt forgery, or unsafe publication."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


@dataclass(frozen=True)
class PRFile:
    path: str
    content_bytes: bytes
    status: str = "added"
    mode: str = "100644"
    file_type: str = "file"
    is_existing_accepted: bool = False


@dataclass(frozen=True)
class PRIntakeRequest:
    pr_number: int
    head_sha: str
    author_id: int
    author_login: str
    submitted_at_utc: str
    files: tuple[PRFile, ...]


@dataclass(frozen=True)
class ScreeningOutcome:
    ok: bool
    role: str
    rejection_code: str | None
    errors: tuple[str, ...]
    pr_number: int
    head_sha: str
    submission_dir: str | None = None
    race_id: str | None = None
    spec_version: int | None = None
    submission_id: str | None = None
    track: str | None = None
    candidate_file: str | None = None
    candidate_bytes: bytes | None = None
    candidate_sha256: str | None = None
    contract_sha256: str | None = None
    parent_id: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class SignedPRReceipt:
    payload: dict[str, Any]
    key_id: str
    algorithm: str
    signature_b64: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "payload": dict(self.payload),
            "key_id": self.key_id,
            "algorithm": self.algorithm,
            "signature_b64": self.signature_b64,
        }


def _check_forbidden_recursive(obj: Any, label: str, errors: list[str]) -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if str(k).lower() in FORBIDDEN_KEYS:
                errors.append(f"{label}: forbidden key {k!r} rejected.")
            _check_forbidden_recursive(v, label, errors)
    elif isinstance(obj, list):
        for item in obj:
            _check_forbidden_recursive(item, label, errors)


class ScreenRole:
    """Least-privilege intake screener (`bot-intake-screener`)."""

    role = BOT_INTAKE_SCREENER

    def screen(
        self,
        req: PRIntakeRequest,
        *,
        intake_paused: bool = True,
        open_races: Mapping[str, Mapping[str, Any]] | None = None,
        existing_accepted_dirs: frozenset[str] = frozenset(),
        expected_head_sha: str | None = None,
    ) -> ScreeningOutcome:
        errors: list[str] = []
        if req.pr_number < 1:
            return ScreeningOutcome(False, self.role.name, "invalid_pr", ("pr_number must be positive.",), req.pr_number, req.head_sha)
        if not SHA1_RE.fullmatch(req.head_sha):
            return ScreeningOutcome(False, self.role.name, "invalid_head_sha", ("head_sha must be 40-char lowercase hex.",), req.pr_number, req.head_sha)
        if expected_head_sha is not None and req.head_sha != expected_head_sha:
            return ScreeningOutcome(
                False,
                self.role.name,
                "head_sha_mismatch",
                (f"PR head SHA changed: expected {expected_head_sha}, got {req.head_sha}.",),
                req.pr_number,
                req.head_sha,
            )
        if req.author_id <= 0 or not req.author_login:
            return ScreeningOutcome(False, self.role.name, "invalid_author", ("Authenticated numeric author_id and login required.",), req.pr_number, req.head_sha)
        if not req.files:
            return ScreeningOutcome(False, self.role.name, "empty_pr", ("Submission PR has no files.",), req.pr_number, req.head_sha)
        if len(req.files) > MAX_PR_FILES:
            return ScreeningOutcome(False, self.role.name, "too_many_files", (f"Max {MAX_PR_FILES} files per PR.",), req.pr_number, req.head_sha)

        dirs: set[str] = set()
        by_name: dict[str, PRFile] = {}
        total_bytes = 0
        rejection_code: str | None = None

        def _fail(code: str, msg: str) -> None:
            nonlocal rejection_code
            if rejection_code is None:
                rejection_code = code
            errors.append(msg)

        for pf in req.files:
            raw_path = pf.path
            if (
                not raw_path
                or "\\" in raw_path
                or raw_path.startswith("/")
                or any(ord(c) < 32 or ord(c) == 127 for c in raw_path)
                or any(p in ("", ".", "..") or p.startswith(".") for p in raw_path.split("/"))
            ):
                _fail("forbidden_path", f"Invalid/hidden/traversal path rejected: {raw_path!r}.")
                continue
            low = raw_path.lower()
            if any((low.startswith(p.lower()) if p.endswith("/") else low == p.lower()) for p in PROTECTED_PREFIXES):
                _fail("forbidden_path", f"Protected control path rejected: {raw_path!r}.")
                continue
            if pf.file_type != "file" or pf.mode != "100644":
                _fail("forbidden_file_type", f"Non-regular or executable entry rejected: {raw_path!r} (type={pf.file_type}, mode={pf.mode}).")
            if pf.status != "added" or pf.is_existing_accepted:
                _fail("existing_record_immutable", f"Existing record edit/delete/rename rejected: {raw_path!r}.")

            parts = raw_path.split("/")
            if len(parts) != 5 or parts[0] != "submissions":
                _fail("forbidden_path", f"Path must match submissions/<RACE>/<VERSION>/<SUBMISSION_ID>/<FILE>: {raw_path!r}.")
                continue
            _, race_seg, ver_seg, sub_seg, fname = parts
            if fname not in ALLOWED_FILENAMES:
                _fail("forbidden_file_type", f"Unapproved filename {fname!r}.")
                continue
            if fname in by_name:
                _fail("duplicate_file", f"Duplicate filename {fname!r}.")
                continue
            sub_dir = "/".join(parts[:4])
            if sub_dir in existing_accepted_dirs:
                _fail("existing_record_immutable", f"Accepted directory already exists: {sub_dir}.")
            dirs.add(sub_dir)
            by_name[fname] = pf

            data = bytes(pf.content_bytes)
            if len(data) > FILE_BYTE_LIMITS[fname]:
                _fail("payload_too_large", f"{fname} exceeds {FILE_BYTE_LIMITS[fname]} bytes.")
            if len(data) == 0 and fname != "notes.md":
                _fail("invalid_payload", f"{fname} must not be empty.")
            if b"\x00" in data or any(data.startswith(m) for m in BINARY_MAGIC):
                _fail("forbidden_file_type", f"{fname} contains binary/executable payload.")
            total_bytes += len(data)

        if total_bytes > MAX_TOTAL_PR_BYTES:
            _fail("payload_too_large", f"Total PR size {total_bytes} exceeds {MAX_TOTAL_PR_BYTES} bytes.")
        if len(dirs) != 1:
            _fail("invalid_payload", f"Expected exactly 1 submission directory, got {sorted(dirs)}.")
            return ScreeningOutcome(False, self.role.name, rejection_code or "invalid_payload", tuple(errors), req.pr_number, req.head_sha)

        sub_dir = next(iter(dirs))
        _, path_race, path_ver_seg, path_sub_id = sub_dir.split("/")
        vm = VERSION_SEG_RE.fullmatch(path_ver_seg)
        path_spec_ver = int(vm.group(1)) if vm else -1
        is_opt = bool(OPTIMISER_RACE_RE.fullmatch(path_race))

        if "metadata.json" not in by_name:
            _fail("metadata_mismatch", "Missing metadata.json.")
        cands = sorted(k for k in by_name if k in CANDIDATE_FILENAMES)
        if len(cands) != 1:
            _fail("invalid_payload", f"Expected exactly 1 candidate file, got {cands}.")
        if "candidate.obean" in by_name and not is_opt:
            _fail("obean_wrong_track", ".obean is strictly rejected outside optimiser track (OPT-*).")

        cand_name = cands[0] if len(cands) == 1 else None
        cand_bytes = by_name[cand_name].content_bytes if cand_name else None
        cand_sha = hashlib.sha256(cand_bytes).hexdigest() if cand_bytes is not None else None

        meta: dict[str, Any] = {}
        if "metadata.json" in by_name:
            try:
                parsed = parse_strict_json_bytes(by_name["metadata.json"].content_bytes)
            except CASError as exc:
                _fail("invalid_payload", f"metadata.json strict JSON error: {exc}")
                parsed = None
            if isinstance(parsed, dict):
                meta = parsed
                _check_forbidden_recursive(meta, "metadata.json", errors)
                if any("forbidden key" in e for e in errors) and rejection_code is None:
                    rejection_code = "self_declared_field"
                extra = sorted(set(meta.keys()) - ALLOWED_METADATA_KEYS)
                missing = sorted(REQUIRED_METADATA_KEYS - set(meta.keys()))
                if extra:
                    _fail("metadata_mismatch", f"Unknown metadata keys: {extra}.")
                if missing:
                    _fail("metadata_mismatch", f"Missing metadata keys: {missing}.")
                if meta.get("schema_version") != METADATA_SCHEMA_VERSION:
                    _fail("metadata_mismatch", "Invalid metadata schema_version.")
                track = meta.get("track")
                if track == "algorithm" and (not ALGORITHM_RACE_RE.fullmatch(path_race) or cand_name == "candidate.obean"):
                    _fail("obean_wrong_track" if cand_name == "candidate.obean" else "metadata_mismatch", "Track/race/candidate mismatch for algorithm track.")
                elif track == "optimiser" and (not is_opt or cand_name != "candidate.obean"):
                    _fail("obean_wrong_track", "Optimiser track requires OPT-* race_id and candidate.obean.")
                elif track not in ("algorithm", "optimiser"):
                    _fail("metadata_mismatch", f"Invalid track {track!r}.")
                if meta.get("race_id") != path_race or meta.get("spec_version") != path_spec_ver or meta.get("submission_id") != path_sub_id:
                    _fail("metadata_mismatch", "metadata.json identifiers do not match PR path.")
                if meta.get("candidate_file") != cand_name:
                    _fail("metadata_mismatch", "metadata.json candidate_file mismatch.")
                if cand_sha is not None and meta.get("candidate_sha256") != cand_sha:
                    _fail("metadata_mismatch", "metadata.json candidate_sha256 mismatch.")
                if meta.get("unpaid_ack") is not True or meta.get("contribution_consent") is not True:
                    _fail("missing_consent", "unpaid_ack and contribution_consent must be strictly true.")
            elif parsed is not None:
                _fail("metadata_mismatch", "metadata.json root must be an object.")

        if cand_name == "plan.json" and cand_bytes is not None:
            try:
                plan_obj = parse_strict_json_bytes(cand_bytes)
                if not isinstance(plan_obj, dict):
                    _fail("invalid_payload", "plan.json root must be an object.")
                else:
                    plan_errs: list[str] = []
                    _check_forbidden_recursive(plan_obj, "plan.json", plan_errs)
                    for e in plan_errs:
                        _fail("self_declared_field", e)
            except CASError as exc:
                _fail("invalid_payload", f"plan.json strict JSON error: {exc}")

        if not errors:
            if intake_paused:
                _fail("intake_paused", "Competitive intake is currently paused.")
            elif open_races is not None:
                race_meta = open_races.get(path_race)
                if race_meta is None or race_meta.get("status") != "open":
                    _fail("race_not_open", f"Race {path_race!r} is not open for competitive submissions.")
                elif int(race_meta.get("spec_version", -1)) != path_spec_ver:
                    _fail("version_mismatch", f"Spec version v{path_spec_ver} does not match open v{race_meta.get('spec_version')}.")
                else:
                    exp_contract = race_meta.get("contract_sha256")
                    if exp_contract is not None and meta.get("contract_sha256") != exp_contract:
                        _fail("contract_digest_mismatch", "contract_sha256 does not match frozen race contract.")

        return ScreeningOutcome(
            ok=len(errors) == 0,
            role=self.role.name,
            rejection_code=rejection_code,
            errors=tuple(errors),
            pr_number=req.pr_number,
            head_sha=req.head_sha,
            submission_dir=sub_dir,
            race_id=path_race,
            spec_version=path_spec_ver if path_spec_ver > 0 else None,
            submission_id=path_sub_id,
            track=meta.get("track"),
            candidate_file=cand_name,
            candidate_bytes=cand_bytes,
            candidate_sha256=cand_sha,
            contract_sha256=meta.get("contract_sha256"),
            parent_id=meta.get("parent_id"),
            metadata=dict(meta),
        )


VerifierCallback = Callable[[ScreeningOutcome, int | None], Mapping[str, Any]]


def _canonical_receipt_message(payload: Mapping[str, Any]) -> bytes:
    return PR_RECEIPT_DOMAIN + canonical_json_bytes(dict(payload))


class IsolatedVerifyRole:
    """Offline isolated verifier role (`bot-verifier-runner`) emitting asymmetric receipts."""

    role = BOT_VERIFIER_RUNNER

    def verify_and_sign(
        self,
        screened: ScreeningOutcome,
        *,
        incumbent_cost: int | None,
        verifier_fn: VerifierCallback,
        key_id: str,
        private_key_path: Path,
        algorithm: str = t_signing.ALG_ED25519,
        verified_at_utc: str | None = None,
    ) -> SignedPRReceipt:
        if not screened.ok or screened.candidate_sha256 is None or screened.race_id is None:
            raise PRIntakeError("Cannot verify a submission that failed screening.")
        norm_alg = validate_asymmetric_scheme(algorithm)
        raw_res = dict(verifier_fn(screened, incumbent_cost))

        if raw_res.get("llm_judgement_used", False) is not False:
            raise PRIntakeError("Zero-LLM invariant violated: verifier reported llm_judgement_used != False.")
        proof_verified = raw_res.get("proof_verified") is True
        replay_digest = raw_res.get("formal_replay_digest")
        cost = raw_res.get("cost")
        if proof_verified:
            if replay_digest != screened.candidate_sha256:
                raise PRIntakeError("formal_replay_digest does not match immutable candidate_sha256.")
            if isinstance(cost, bool) or not isinstance(cost, int) or cost < 0:
                raise PRIntakeError("Verifier returned invalid integer cost.")

        payload: dict[str, Any] = {
            "schema_version": PR_RECEIPT_SCHEMA_VERSION,
            "role": self.role.name,
            "pr_number": screened.pr_number,
            "head_sha": screened.head_sha,
            "submission_dir": screened.submission_dir,
            "race_id": screened.race_id,
            "spec_version": screened.spec_version,
            "submission_id": screened.submission_id,
            "contract_sha256": screened.contract_sha256,
            "parent_id": screened.parent_id,
            "candidate_sha256": screened.candidate_sha256,
            "proof_verified": proof_verified,
            "formal_replay_digest": replay_digest,
            "derived_cost": cost if proof_verified else None,
            "incumbent_cost_at_verify": incumbent_cost,
            "llm_judgement_used": False,
            "verified_at_utc": verified_at_utc or _utc_now(),
        }
        sig = t_signing.sign_bytes(_canonical_receipt_message(payload), private_key_path, algorithm=norm_alg)
        return SignedPRReceipt(
            payload=payload,
            key_id=key_id,
            algorithm=norm_alg,
            signature_b64=base64.b64encode(sig).decode("ascii"),
        )


def verify_signed_pr_receipt(
    receipt: SignedPRReceipt | Mapping[str, Any],
    *,
    public_key_path: Path,
    expected_key_id: str | None = None,
) -> dict[str, Any]:
    """Cryptographically verify an asymmetric `SignedPRReceipt`."""
    obj = receipt.to_dict() if isinstance(receipt, SignedPRReceipt) else dict(receipt)
    alg = validate_asymmetric_scheme(str(obj.get("algorithm") or ""))
    key_id = str(obj.get("key_id") or "")
    if expected_key_id is not None and key_id != expected_key_id:
        raise PRIntakeError(f"Unexpected verifier key_id {key_id!r} (expected {expected_key_id!r}).")
    payload = obj.get("payload")
    if not isinstance(payload, Mapping) or payload.get("schema_version") != PR_RECEIPT_SCHEMA_VERSION:
        raise PRIntakeError("Invalid PR receipt schema_version.")
    if payload.get("llm_judgement_used", False) is not False:
        raise PRIntakeError("Receipt violates zero-LLM acceptance invariant.")
    try:
        sig_bytes = base64.b64decode(str(obj.get("signature_b64") or ""), validate=True)
    except Exception as exc:
        raise PRIntakeError(f"Malformed receipt signature_b64: {exc}") from exc
    ok = t_signing.verify_signature(
        _canonical_receipt_message(payload),
        sig_bytes,
        public_key_path,
        algorithm=alg,
    )
    if not ok:
        raise PRIntakeError("PR verifier receipt signature verification failed.")
    return dict(payload)


def reconcile_concurrent_prs(
    verified_receipts: Sequence[Mapping[str, Any]],
    *,
    current_incumbent_cost: int | None,
) -> dict[str, Any]:
    """Deterministically reconcile concurrent verified PRs for one race version.

    Ordering: `(derived_cost, submitted_at_utc, pr_number, candidate_sha256)`.
    Strict lower cost beats `current_incumbent_cost`; ties preserve the earlier entry!
    """
    valid: list[dict[str, Any]] = []
    rejected: list[dict[str, Any]] = []

    for item in verified_receipts:
        if item.get("proof_verified") is not True:
            rejected.append({
                "pr_number": item.get("pr_number"),
                "candidate_sha256": item.get("candidate_sha256"),
                "reason": "proof_not_verified",
            })
            continue
        cost = item.get("derived_cost")
        if isinstance(cost, bool) or not isinstance(cost, int) or cost < 0:
            rejected.append({
                "pr_number": item.get("pr_number"),
                "candidate_sha256": item.get("candidate_sha256"),
                "reason": "invalid_cost",
            })
            continue
        valid.append(dict(item))

    valid.sort(
        key=lambda r: (
            int(r["derived_cost"]),
            str(r.get("submitted_at_utc") or r.get("verified_at_utc") or ""),
            int(r.get("pr_number") or 0),
            str(r.get("candidate_sha256") or ""),
        )
    )

    winner: dict[str, Any] | None = None
    best = current_incumbent_cost
    for item in valid:
        cost = int(item["derived_cost"])
        if winner is None and (best is None or cost < best):
            winner = item
            best = cost
        elif winner is not None:
            reason = "tied_earlier_entry_preserved" if cost == best else "superseded_by_better_concurrent_pr"
            rejected.append({
                "pr_number": item.get("pr_number"),
                "candidate_sha256": item.get("candidate_sha256"),
                "derived_cost": cost,
                "reason": reason,
            })
        else:
            rejected.append({
                "pr_number": item.get("pr_number"),
                "candidate_sha256": item.get("candidate_sha256"),
                "derived_cost": cost,
                "reason": "no_strict_improvement",
            })

    return {
        "winner": winner,
        "rejected": rejected,
        "new_incumbent_cost": best,
    }


class PublishRole:
    """Data-only publisher (`bot-data-publisher`) with head-SHA, incumbent, and rollback checks."""

    role = BOT_DATA_PUBLISHER

    def __init__(
        self,
        *,
        config: AutonomyConfig | None = None,
        stage_1_2_enabled: bool = False,
        state_root: str | Path,
        verifier_public_key_path: Path,
        verifier_key_id: str | None = None,
    ) -> None:
        self.config = config if config is not None else default_production_config()
        self.stage_1_2_enabled = bool(stage_1_2_enabled)
        self.state_root = Path(state_root)
        self.state_root.mkdir(parents=True, exist_ok=True)
        self.verifier_public_key_path = verifier_public_key_path
        self.verifier_key_id = verifier_key_id
        self._state_file = self.state_root / "data" / "competition" / "pr_publish_state.json"

    def _load_state(self) -> dict[str, Any]:
        if not self._state_file.is_file():
            return {"incumbents": {}, "published_prs": {}, "published_shas": {}}
        return parse_strict_json_bytes(self._state_file.read_bytes())

    def publish(
        self,
        receipt: SignedPRReceipt | Mapping[str, Any],
        *,
        current_pr_head_sha: str,
        current_contract_sha256: str | None,
        current_incumbent_id: str | None = None,
        require_matching_parent: bool = False,
        merge_fn: Callable[[int, str], None] | None = None,
        snapshot_dispatch_fn: Callable[[dict[str, Any]], None] | None = None,
        inject_commit_failure_after: int | None = None,
    ) -> dict[str, Any]:
        # Hard production gate (fail-closed by default).
        if not (
            self.stage_1_2_enabled
            and self.config.pipeline_enabled
            and self.config.publication_enabled
        ):
            return {
                "published": False,
                "status": "publication_disabled",
                "reason": (
                    "Automated publication is disabled by default "
                    f"(stage_1_2_enabled={self.stage_1_2_enabled}, "
                    f"pipeline_enabled={self.config.pipeline_enabled}, "
                    f"publication_enabled={self.config.publication_enabled})."
                ),
            }

        try:
            payload = verify_signed_pr_receipt(
                receipt,
                public_key_path=self.verifier_public_key_path,
                expected_key_id=self.verifier_key_id,
            )
        except PRIntakeError as exc:
            return {"published": False, "status": "invalid_receipt", "reason": str(exc)}

        pr_num = int(payload["pr_number"])
        head_sha = str(payload["head_sha"])
        cand_sha = str(payload["candidate_sha256"])
        race_id = str(payload["race_id"])
        spec_ver = int(payload["spec_version"])
        key = f"{race_id}:v{spec_ver}"

        if current_pr_head_sha != head_sha:
            return {
                "published": False,
                "status": "head_sha_changed",
                "reason": f"PR #{pr_num} head SHA moved ({head_sha} -> {current_pr_head_sha}); re-verification required.",
            }
        if current_contract_sha256 is not None and payload.get("contract_sha256") != current_contract_sha256:
            return {
                "published": False,
                "status": "contract_digest_mismatch",
                "reason": "Race contract digest changed before publication.",
            }
        if payload.get("proof_verified") is not True or payload.get("formal_replay_digest") != cand_sha:
            return {
                "published": False,
                "status": "proof_not_verified",
                "reason": "Refusing publication without verified formal proof matching candidate_sha256.",
            }

        prev_state = self._load_state()
        pr_key = str(pr_num)
        existing_pr = prev_state["published_prs"].get(pr_key)
        if existing_pr is not None:
            if existing_pr.get("head_sha") == head_sha and existing_pr.get("candidate_sha256") == cand_sha:
                return {
                    "published": True,
                    "status": "already_published",
                    "idempotent_replay": True,
                    "record": existing_pr,
                }
            return {
                "published": False,
                "status": "duplicate_pr_conflict",
                "reason": f"PR #{pr_num} was already published with a different digest/head.",
            }

        if cand_sha in prev_state["published_shas"]:
            return {
                "published": False,
                "status": "duplicate_candidate",
                "reason": f"Candidate SHA-256 {cand_sha} was already published.",
            }

        if require_matching_parent and current_incumbent_id is not None:
            if payload.get("parent_id") != current_incumbent_id:
                return {
                    "published": False,
                    "status": "stale_parent",
                    "reason": (
                        f"Submission parent {payload.get('parent_id')!r} does not match "
                        f"current incumbent {current_incumbent_id!r}."
                    ),
                }

        derived_cost = payload.get("derived_cost")
        if isinstance(derived_cost, bool) or not isinstance(derived_cost, int) or derived_cost < 0:
            return {"published": False, "status": "invalid_cost", "reason": "Receipt derived_cost must be a non-negative integer."}

        inc = prev_state["incumbents"].get(key)
        if inc is not None and derived_cost >= int(inc["cost"]):
            return {
                "published": False,
                "status": "incumbent_changed_no_improvement",
                "reason": (
                    f"Current incumbent cost {inc['cost']} is already <= candidate cost {derived_cost} "
                    "(earlier entry preserved on ties)."
                ),
            }

        new_record = {
            "pr_number": pr_num,
            "head_sha": head_sha,
            "race_id": race_id,
            "spec_version": spec_ver,
            "submission_id": payload["submission_id"],
            "candidate_sha256": cand_sha,
            "derived_cost": derived_cost,
            "published_at_utc": _utc_now(),
        }
        next_state = {
            "incumbents": {**prev_state["incumbents"], key: {"cost": derived_cost, **new_record}},
            "published_prs": {**prev_state["published_prs"], pr_key: new_record},
            "published_shas": {**prev_state["published_shas"], cand_sha: pr_num},
        }

        prev_bytes = self._state_file.read_bytes() if self._state_file.is_file() else None
        event_rel = f"events/autonomous/pr_{pr_num}_{cand_sha[:12]}.json"
        batch = {
            "data/competition/pr_publish_state.json": (json.dumps(next_state, indent=2, sort_keys=True) + "\n").encode("utf-8"),
            event_rel: (json.dumps(new_record, indent=2, sort_keys=True) + "\n").encode("utf-8"),
        }

        commit_res = commit_data_batch_atomically(
            self.state_root,
            batch,
            actor_role=self.role,
            inject_failure_after=inject_commit_failure_after,
        )
        if not commit_res.get("committed"):
            return {
                "published": False,
                "status": "rolled_back",
                "reason": commit_res.get("error") or str(commit_res.get("reasons")),
                "rolled_back": True,
            }

        try:
            if merge_fn is not None:
                merge_fn(pr_num, head_sha)
            if snapshot_dispatch_fn is not None:
                snapshot_dispatch_fn(new_record)
        except Exception as exc:
            # Roll back committed local state on partial downstream failure.
            if prev_bytes is not None:
                self._state_file.write_bytes(prev_bytes)
            elif self._state_file.is_file():
                self._state_file.unlink()
            ev_path = self.state_root / event_rel
            if ev_path.is_file():
                ev_path.unlink()
            return {
                "published": False,
                "status": "rolled_back",
                "rolled_back": True,
                "reason": f"Downstream merge/dispatch failed and local state was rolled back: {exc}",
            }

        return {
            "published": True,
            "status": "published",
            "idempotent_replay": False,
            "record": new_record,
        }


class PRIntakePipeline:
    """End-to-end 3-role orchestrator (`ScreenRole -> IsolatedVerifyRole -> PublishRole`)."""

    def __init__(
        self,
        *,
        screener: ScreenRole | None = None,
        verifier: IsolatedVerifyRole | None = None,
        publisher: PublishRole | None = None,
    ) -> None:
        self.screener = screener or ScreenRole()
        self.verifier = verifier or IsolatedVerifyRole()
        self.publisher = publisher

    def run_once(
        self,
        req: PRIntakeRequest,
        *,
        intake_paused: bool = True,
        open_races: Mapping[str, Mapping[str, Any]] | None = None,
        existing_accepted_dirs: frozenset[str] = frozenset(),
        incumbent_cost: int | None = None,
        current_incumbent_id: str | None = None,
        verifier_fn: VerifierCallback | None = None,
        key_id: str | None = None,
        private_key_path: Path | None = None,
        algorithm: str = t_signing.ALG_ED25519,
        current_pr_head_sha: str | None = None,
        current_contract_sha256: str | None = None,
        merge_fn: Callable[[int, str], None] | None = None,
        snapshot_dispatch_fn: Callable[[dict[str, Any]], None] | None = None,
    ) -> dict[str, Any]:
        screened = self.screener.screen(
            req,
            intake_paused=intake_paused,
            open_races=open_races,
            existing_accepted_dirs=existing_accepted_dirs,
        )
        if not screened.ok:
            return {
                "status": "rejected_screening",
                "rejection_code": screened.rejection_code,
                "errors": list(screened.errors),
                "published": False,
            }
        if verifier_fn is None or private_key_path is None or key_id is None:
            return {
                "status": "screened_pending_verification",
                "submission_dir": screened.submission_dir,
                "candidate_sha256": screened.candidate_sha256,
                "published": False,
            }
        receipt = self.verifier.verify_and_sign(
            screened,
            incumbent_cost=incumbent_cost,
            verifier_fn=verifier_fn,
            key_id=key_id,
            private_key_path=private_key_path,
            algorithm=algorithm,
        )
        if self.publisher is None:
            return {
                "status": "verified_receipt_issued",
                "receipt": receipt.to_dict(),
                "published": False,
            }
        pub_res = self.publisher.publish(
            receipt,
            current_pr_head_sha=current_pr_head_sha or req.head_sha,
            current_contract_sha256=current_contract_sha256,
            current_incumbent_id=current_incumbent_id,
            merge_fn=merge_fn,
            snapshot_dispatch_fn=snapshot_dispatch_fn,
        )
        return {
            **pub_res,
            "receipt": receipt.to_dict(),
            "autonomous_pipeline_default": AUTONOMOUS_PIPELINE_ENABLED,
        }
