# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Content-addressed storage (CAS) and canonical discovery records for Race to Zero.

Every discovery record is serialized as deterministic canonical UTF-8 JSON
(`sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False`)
and addressed by its lowercase SHA-256 digest at:
    `<store_root>/objects/sha256/<digest[:2]>/<digest>.json`

Reads recompute SHA-256 over the exact file bytes and guard strictly against
path traversal and symlink escapes.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any

DISCOVERY_SCHEMA_VERSION = "rtz-discovery-v1"
DISCOVERY_ID_RE = re.compile(r"^RTZ-[0-9]{6,}$")
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
TIMESTAMP_UTC_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?Z$")
SAFE_REF_RE = re.compile(r"^[A-Za-z0-9._/@:-]{1,256}$")

ALLOWED_SOURCE_KINDS: frozenset[str] = frozenset({
    "json_plan",
    "sbean_bean",
    "sbean_cbean",
})
ALLOWED_EVENT_TYPES: frozenset[str] = frozenset({
    "discovery",
    "correction",
    "revocation",
})


class CASError(ValueError):
    """Raised when a CAS identifier, digest, path, or record schema is invalid."""


class CASTamperError(CASError):
    """Raised when stored object bytes do not match their expected SHA-256 digest."""


def canonical_json_str(obj: Any) -> str:
    """Serialize `obj` as deterministic canonical JSON (UTF-8, no NaN/Inf)."""
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize `obj` as deterministic canonical UTF-8 JSON bytes."""
    return canonical_json_str(obj).encode("utf-8")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise CASError(f"Duplicate JSON key rejected: {key!r}")
        out[key] = val
    return out


def _reject_constant(token: str) -> Any:
    raise CASError(f"Non-standard JSON constant rejected: {token!r}")


def parse_strict_json_bytes(raw: bytes) -> Any:
    """Parse UTF-8 JSON rejecting duplicate keys and NaN/Infinity constants."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CASError(f"Invalid UTF-8 JSON bytes: {exc}") from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_constant,
        )
    except CASError:
        raise
    except json.JSONDecodeError as exc:
        raise CASError(f"Malformed JSON: {exc}") from exc


def sha256_bytes(data: bytes) -> str:
    """Return lowercase 64-hex SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_obj(obj: Any) -> str:
    """Return lowercase 64-hex SHA-256 digest of canonical JSON representation."""
    return sha256_bytes(canonical_json_bytes(obj))


def format_discovery_id(seq: int) -> str:
    """Format a permanent discovery ID (`RTZ-000001` .. `RTZ-NNNNNN`)."""
    if type(seq) is not int or seq < 1:
        raise CASError(f"Discovery sequence number must be an integer >= 1 (got {seq!r}).")
    return f"RTZ-{seq:06d}"


def validate_discovery_id(discovery_id: Any) -> str:
    """Validate permanent discovery ID matching `^RTZ-[0-9]{6,}$`."""
    if type(discovery_id) is not str or not DISCOVERY_ID_RE.match(discovery_id):
        raise CASError(
            f"Invalid discovery_id {discovery_id!r}; expected pattern ^RTZ-[0-9]{{6,}}$."
        )
    return discovery_id


def validate_sha256_hex(digest: Any, label: str = "sha256") -> str:
    """Validate lowercase 64-character hexadecimal SHA-256 digest."""
    if type(digest) is not str or not SHA256_HEX_RE.match(digest):
        raise CASError(f"Invalid {label} {digest!r}; expected 64 lowercase hex chars.")
    return digest


def validate_timestamp_utc(ts: Any, label: str = "timestamp_utc") -> str:
    """Validate ISO-8601 UTC timestamp ending in `Z`."""
    if type(ts) is not str or not TIMESTAMP_UTC_RE.match(ts):
        raise CASError(f"Invalid {label} {ts!r}; expected ISO-8601 UTC ending in 'Z'.")
    return ts


def _validate_safe_ref(ref: str | None, label: str = "source_ref") -> str | None:
    if ref is None:
        return None
    if type(ref) is not str or not SAFE_REF_RE.match(ref):
        raise CASError(f"Invalid {label}: {ref!r}.")
    if ref.startswith("/") or ".." in ref.split("/") or "\\" in ref:
        raise CASError(f"Unsafe path reference in {label}: {ref!r}.")
    return ref


def build_discovery_record(
    *,
    discovery_id: str,
    event_type: str,
    owner_id: str,
    owner_handle: str,
    agent_name: str,
    slot: int,
    race_id: str,
    spec_version: int,
    spec_sha256: str,
    source_kind: str,
    source_sha256: str,
    timestamp_utc: str,
    source_ref: str | None = None,
    parent_discovery_id: str | None = None,
    parent_content_sha256: str | None = None,
    proof: dict[str, Any] | None = None,
    benchmarks: list[dict[str, Any]] | None = None,
    corrects_discovery_id: str | None = None,
    revokes_discovery_id: str | None = None,
    reason: str | None = None,
) -> dict[str, Any]:
    """Build a canonical `rtz-discovery-v1` record linking all provenance metadata."""
    validate_discovery_id(discovery_id)
    if event_type not in ALLOWED_EVENT_TYPES:
        raise CASError(f"Invalid event_type {event_type!r}; allowed: {sorted(ALLOWED_EVENT_TYPES)}.")
    if type(owner_id) is not str or not owner_id:
        raise CASError("owner_id must be a non-empty string.")
    if type(owner_handle) is not str or not owner_handle:
        raise CASError("owner_handle must be a non-empty string.")
    if type(agent_name) is not str or not agent_name:
        raise CASError("agent_name must be a non-empty string.")
    if type(slot) is not int or slot < 1:
        raise CASError("slot must be an integer >= 1.")
    if type(race_id) is not str or not race_id:
        raise CASError("race_id must be a non-empty string.")
    if type(spec_version) is not int or spec_version < 1:
        raise CASError("spec_version must be an integer >= 1.")
    validate_sha256_hex(spec_sha256, "spec_sha256")
    if source_kind not in ALLOWED_SOURCE_KINDS:
        raise CASError(
            f"Invalid source_kind {source_kind!r}; allowed: {sorted(ALLOWED_SOURCE_KINDS)}."
        )
    validate_sha256_hex(source_sha256, "source_sha256")
    validate_timestamp_utc(timestamp_utc)
    safe_ref = _validate_safe_ref(source_ref, "source_ref")

    if (parent_discovery_id is None) != (parent_content_sha256 is None):
        raise CASError("parent_discovery_id and parent_content_sha256 must both be set or both be null.")
    if parent_discovery_id is not None:
        validate_discovery_id(parent_discovery_id)
        validate_sha256_hex(parent_content_sha256, "parent_content_sha256")

    normalized_proof: dict[str, Any] | None = None
    if proof is not None:
        if not isinstance(proof, dict):
            raise CASError("proof must be a dict or None.")
        receipt_digest = validate_sha256_hex(proof.get("receipt_sha256"), "proof.receipt_sha256")
        theorem = proof.get("theorem")
        if theorem is not None and (type(theorem) is not str or not theorem):
            raise CASError("proof.theorem must be a non-empty string or None.")
        axioms = proof.get("axioms", [])
        if not isinstance(axioms, list) or not all(type(a) is str for a in axioms):
            raise CASError("proof.axioms must be a list of strings.")
        cost = proof.get("cost")
        if cost is not None and (type(cost) is not int or cost < 0):
            raise CASError("proof.cost must be a non-negative integer or None.")
        lean_version = proof.get("lean_version")
        if lean_version is not None and type(lean_version) is not str:
            raise CASError("proof.lean_version must be a string or None.")
        normalized_proof = {
            "receipt_sha256": receipt_digest,
            "theorem": theorem,
            "axioms": sorted(set(axioms)),
            "cost": cost,
            "lean_version": lean_version,
        }

    normalized_benchmarks: list[dict[str, Any]] = []
    for i, bench in enumerate(benchmarks or []):
        if not isinstance(bench, dict):
            raise CASError(f"benchmarks[{i}] must be a dict.")
        b_digest = validate_sha256_hex(
            bench.get("receipt_sha256"), f"benchmarks[{i}].receipt_sha256"
        )
        normalized_benchmarks.append({
            "receipt_sha256": b_digest,
            "operator_id": str(bench.get("operator_id", "")),
            "hardware_class": str(bench.get("hardware_class", "")),
            "precision": str(bench.get("precision", "")),
            "status": str(bench.get("status", "pending")),
        })

    if corrects_discovery_id is not None:
        validate_discovery_id(corrects_discovery_id)
    if revokes_discovery_id is not None:
        validate_discovery_id(revokes_discovery_id)
    if event_type == "correction" and corrects_discovery_id is None:
        raise CASError("correction record requires corrects_discovery_id.")
    if event_type == "revocation" and revokes_discovery_id is None:
        raise CASError("revocation record requires revokes_discovery_id.")
    if reason is not None and type(reason) is not str:
        raise CASError("reason must be a string or None.")

    return {
        "schema_version": DISCOVERY_SCHEMA_VERSION,
        "discovery_id": discovery_id,
        "event_type": event_type,
        "contributor": {
            "owner_id": owner_id,
            "owner_handle": owner_handle,
            "agent_name": agent_name,
            "slot": slot,
        },
        "parent": {
            "parent_discovery_id": parent_discovery_id,
            "parent_content_sha256": parent_content_sha256,
        },
        "spec": {
            "race_id": race_id,
            "spec_version": spec_version,
            "spec_sha256": spec_sha256,
        },
        "source": {
            "source_kind": source_kind,
            "source_sha256": source_sha256,
            "source_ref": safe_ref,
        },
        "proof": normalized_proof,
        "benchmarks": normalized_benchmarks,
        "links": {
            "corrects_discovery_id": corrects_discovery_id,
            "revokes_discovery_id": revokes_discovery_id,
            "reason": reason,
        },
        "timestamp_utc": timestamp_utc,
    }


class ContentStore:
    """Content-addressed object store at `<root>/objects/sha256/<ab>/<digest>.json`."""

    def __init__(self, root: Path) -> None:
        self.root = Path(root)
        self.objects_dir = self.root / "objects" / "sha256"

    def object_path(self, digest: str) -> Path:
        """Resolve validated SHA-256 digest to a safe path inside `self.objects_dir`."""
        valid = validate_sha256_hex(digest, "object digest")
        base_resolved = self.objects_dir.resolve()
        candidate = (base_resolved / valid[:2] / f"{valid}.json")
        # Guard strictly against traversal or symlink escapes.
        if candidate.is_symlink():
            raise CASError(f"Symlink object rejected for digest {valid}.")
        parent_dir = candidate.parent
        if parent_dir.is_symlink():
            raise CASError(f"Symlink shard directory rejected for digest {valid}.")
        resolved = candidate.resolve()
        try:
            resolved.relative_to(base_resolved)
        except ValueError as exc:
            raise CASError(f"Path traversal blocked for digest {valid}.") from exc
        return resolved

    def put_json(self, obj: Any) -> str:
        """Store `obj` as canonical JSON bytes and return its SHA-256 hex digest."""
        raw = canonical_json_bytes(obj)
        digest = sha256_bytes(raw)
        path = self.object_path(digest)
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            existing = path.read_bytes()
            if sha256_bytes(existing) != digest:
                raise CASTamperError(
                    f"Existing CAS object {digest} failed integrity verification."
                )
            return digest
        fd, tmp_name = tempfile.mkstemp(prefix=".tmp_cas_", dir=path.parent)
        try:
            with os.fdopen(fd, "wb") as fh:
                fh.write(raw)
                fh.flush()
                os.fsync(fh.fileno())
            os.replace(tmp_name, path)
        except Exception:
            if os.path.exists(tmp_name):
                os.unlink(tmp_name)
            raise
        return digest

    def get_bytes(self, digest: str) -> bytes:
        """Read object bytes and verify SHA-256 matches `digest` exactly."""
        path = self.object_path(digest)
        if not path.is_file():
            raise FileNotFoundError(f"CAS object not found: {digest}")
        raw = path.read_bytes()
        actual = sha256_bytes(raw)
        if actual != digest:
            raise CASTamperError(
                f"CAS integrity mismatch for {digest}: actual SHA-256 is {actual}."
            )
        return raw

    def get_json(self, digest: str) -> Any:
        """Read, SHA-256 verify, and strictly parse a canonical JSON object."""
        raw = self.get_bytes(digest)
        return parse_strict_json_bytes(raw)

    def exists(self, digest: str) -> bool:
        """Return True iff object exists at its validated safe path."""
        return self.object_path(digest).is_file()

    def list_digests(self) -> list[str]:
        """Return sorted list of SHA-256 digests stored in the CAS."""
        if not self.objects_dir.exists():
            return []
        digests: list[str] = []
        for shard in sorted(self.objects_dir.iterdir()):
            if not shard.is_dir() or shard.is_symlink():
                continue
            for obj_file in sorted(shard.iterdir()):
                if obj_file.is_file() and not obj_file.is_symlink() and obj_file.suffix == ".json":
                    stem = obj_file.stem
                    if SHA256_HEX_RE.match(stem):
                        digests.append(stem)
        return sorted(digests)
