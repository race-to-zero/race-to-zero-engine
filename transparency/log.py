# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Append-only hash-linked JSONL event log and RFC 6962-style Merkle tree.

Domain separation follows RFC 6962 §2.1 to prevent second-preimage attacks:
- Empty tree root: `SHA-256(b"")` (`e3b0c442...`)
- Leaf hash: `SHA-256(0x00 || leaf_bytes)`
- Internal node hash: `SHA-256(0x01 || left_digest || right_digest)`
- Split point for `n > 1`: largest power of two strictly less than `n`
  (no duplicate-leaf padding).
"""

from __future__ import annotations

import hashlib
import hmac
from pathlib import Path
from typing import Any, Sequence

from .cas import (
    ALLOWED_EVENT_TYPES,
    CASError,
    canonical_json_bytes,
    canonical_json_str,
    parse_strict_json_bytes,
    sha256_obj,
    validate_discovery_id,
    validate_sha256_hex,
    validate_timestamp_utc,
)

ZERO_HASH = "0" * 64
EMPTY_TREE_ROOT = hashlib.sha256(b"").hexdigest()

REQUIRED_EVENT_KEYS: frozenset[str] = frozenset({
    "seq",
    "prev_event_sha256",
    "event_sha256",
    "discovery_id",
    "event_type",
    "content_sha256",
    "timestamp_utc",
    "payload",
})


class LogIntegrityError(ValueError):
    """Raised when an append-only event log fails chain or consistency checks."""


def _largest_power_of_two_lt(n: int) -> int:
    if n <= 1:
        raise ValueError(f"Expected n > 1, got {n}")
    return 1 << ((n - 1).bit_length() - 1)


def hash_leaf(data: bytes) -> bytes:
    """RFC 6962 leaf digest: SHA-256(0x00 || data)."""
    return hashlib.sha256(b"\x00" + data).digest()


def hash_node(left: bytes, right: bytes) -> bytes:
    """RFC 6962 internal node digest: SHA-256(0x01 || left || right)."""
    return hashlib.sha256(b"\x01" + left + right).digest()


def _merkle_tree_hash(leaves: Sequence[bytes]) -> bytes:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return hash_leaf(leaves[0])
    k = _largest_power_of_two_lt(n)
    return hash_node(_merkle_tree_hash(leaves[:k]), _merkle_tree_hash(leaves[k:]))


def compute_merkle_root(leaves: Sequence[bytes]) -> str:
    """Compute lowercase 64-hex RFC 6962 Merkle root over `leaves`."""
    return _merkle_tree_hash(leaves).hex()


def compute_inclusion_proof(
    leaves: Sequence[bytes],
    index: int,
) -> list[dict[str, str]]:
    """Compute bottom-up RFC 6962 Merkle inclusion proof for `leaves[index]`."""
    n = len(leaves)
    if type(index) is not int or index < 0 or index >= n:
        raise ValueError(f"Leaf index {index} out of range for tree_size {n}.")

    def _audit(sub: Sequence[bytes], idx: int) -> list[dict[str, str]]:
        m = len(sub)
        if m == 1:
            return []
        k = _largest_power_of_two_lt(m)
        if idx < k:
            path = _audit(sub[:k], idx)
            path.append({"position": "right", "hash": _merkle_tree_hash(sub[k:]).hex()})
            return path
        path = _audit(sub[k:], idx - k)
        path.append({"position": "left", "hash": _merkle_tree_hash(sub[:k]).hex()})
        return path

    return _audit(leaves, index)


def verify_inclusion_proof(
    leaf: bytes,
    index: int,
    tree_size: int,
    proof: Sequence[dict[str, str]],
    expected_root: str,
) -> bool:
    """Verify RFC 6962 Merkle inclusion proof strictly against `expected_root`."""
    if type(index) is not int or type(tree_size) is not int:
        return False
    if tree_size <= 0 or index < 0 or index >= tree_size:
        return False
    try:
        expected = validate_sha256_hex(expected_root, "expected_root")
    except CASError:
        return False

    # Derive the exact expected sibling positions from (index, tree_size).
    expected_positions: list[str] = []
    size = tree_size
    idx = index
    while size > 1:
        k = _largest_power_of_two_lt(size)
        if idx < k:
            expected_positions.append("right")
            size = k
        else:
            expected_positions.append("left")
            idx -= k
            size -= k
    expected_positions.reverse()

    if len(proof) != len(expected_positions):
        return False

    acc = hash_leaf(leaf)
    for step, want_pos in zip(proof, expected_positions):
        if not isinstance(step, dict):
            return False
        pos = step.get("position")
        sib_hex = step.get("hash")
        if pos != want_pos:
            return False
        try:
            sib = bytes.fromhex(validate_sha256_hex(sib_hex, "proof hash"))
        except CASError:
            return False
        if pos == "left":
            acc = hash_node(sib, acc)
        else:
            acc = hash_node(acc, sib)

    return hmac.compare_digest(acc.hex(), expected)


def compute_event_sha256(event_body: dict[str, Any]) -> str:
    """Compute SHA-256 over canonical JSON of event excluding `event_sha256`."""
    body = {k: v for k, v in event_body.items() if k != "event_sha256"}
    return sha256_obj(body)


def build_log_event(
    *,
    seq: int,
    prev_event_sha256: str,
    discovery_id: str,
    event_type: str,
    content_sha256: str,
    timestamp_utc: str,
    payload: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Construct and hash a single append-only transparency log event."""
    if type(seq) is not int or seq < 1:
        raise LogIntegrityError(f"Event seq must be an integer >= 1 (got {seq!r}).")
    if seq == 1:
        if prev_event_sha256 != ZERO_HASH:
            raise LogIntegrityError(f"Genesis event (seq=1) must use prev_event_sha256={ZERO_HASH}.")
    else:
        validate_sha256_hex(prev_event_sha256, "prev_event_sha256")
    validate_discovery_id(discovery_id)
    if event_type not in ALLOWED_EVENT_TYPES:
        raise LogIntegrityError(
            f"Invalid event_type {event_type!r}; allowed: {sorted(ALLOWED_EVENT_TYPES)}."
        )
    validate_sha256_hex(content_sha256, "content_sha256")
    validate_timestamp_utc(timestamp_utc)
    if payload is None:
        payload_dict: dict[str, Any] = {}
    elif isinstance(payload, dict):
        payload_dict = payload
    else:
        raise LogIntegrityError("Event payload must be a JSON object.")

    body: dict[str, Any] = {
        "seq": seq,
        "prev_event_sha256": prev_event_sha256,
        "discovery_id": discovery_id,
        "event_type": event_type,
        "content_sha256": content_sha256,
        "timestamp_utc": timestamp_utc,
        "payload": payload_dict,
    }
    body["event_sha256"] = compute_event_sha256(body)
    return body


def load_log_events(ledger_path: Path) -> list[dict[str, Any]]:
    """Load JSONL events strictly (empty file -> empty list)."""
    path = Path(ledger_path)
    if not path.is_file():
        raise FileNotFoundError(f"Transparency ledger not found: {path}")
    raw = path.read_bytes()
    if not raw:
        return []
    events: list[dict[str, Any]] = []
    for line_no, raw_line in enumerate(raw.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        try:
            obj = parse_strict_json_bytes(stripped)
        except CASError as exc:
            raise LogIntegrityError(f"Line {line_no} invalid JSON: {exc}") from exc
        if not isinstance(obj, dict):
            raise LogIntegrityError(f"Line {line_no} must be a JSON object.")
        events.append(obj)
    return events


def append_event(
    ledger_path: Path,
    *,
    discovery_id: str,
    event_type: str,
    content_sha256: str,
    timestamp_utc: str,
    payload: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Verify existing chain, then append one canonical hash-linked event line."""
    path = Path(ledger_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        existing = load_log_events(path)
        ok, errors = verify_hash_chain(existing)
        if not ok:
            raise LogIntegrityError(
                "Refusing to append to invalid ledger: " + "; ".join(errors)
            )
    else:
        existing = []

    seq = len(existing) + 1
    prev_hash = existing[-1]["event_sha256"] if existing else ZERO_HASH
    ev = build_log_event(
        seq=seq,
        prev_event_sha256=prev_hash,
        discovery_id=discovery_id,
        event_type=event_type,
        content_sha256=content_sha256,
        timestamp_utc=timestamp_utc,
        payload=payload,
    )
    line = canonical_json_str(ev) + "\n"
    with path.open("a", encoding="utf-8") as fh:
        fh.write(line)
        fh.flush()
    return ev


def event_leaf_bytes(event: dict[str, Any]) -> bytes:
    """Return the canonical 32-byte Merkle leaf input for an event."""
    return bytes.fromhex(validate_sha256_hex(event["event_sha256"], "event_sha256"))


def events_merkle_root(events: Sequence[dict[str, Any]]) -> str:
    """Compute RFC 6962 Merkle root over a sequence of validated log events."""
    if not events:
        return EMPTY_TREE_ROOT
    return compute_merkle_root([event_leaf_bytes(ev) for ev in events])


def verify_hash_chain(events: Sequence[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Verify full hash-chain integrity; fails closed on any tamper/reorder/gap."""
    errors: list[str] = []
    expected_prev = ZERO_HASH

    for idx, ev in enumerate(events, start=1):
        if not isinstance(ev, dict):
            errors.append(f"Event {idx} is not a JSON object.")
            return False, errors

        keys = set(ev.keys())
        missing = sorted(REQUIRED_EVENT_KEYS - keys)
        unknown = sorted(keys - REQUIRED_EVENT_KEYS)
        if missing:
            errors.append(f"Event {idx} missing key(s): {missing}.")
        if unknown:
            errors.append(f"Event {idx} unknown key(s): {unknown}.")
        if missing or unknown:
            return False, errors

        seq = ev["seq"]
        if type(seq) is not int or seq != idx:
            errors.append(f"Event {idx} has non-contiguous seq={seq!r} (expected {idx}).")

        prev_hash = ev["prev_event_sha256"]
        if prev_hash != expected_prev:
            errors.append(
                f"Event {idx} prev_event_sha256 mismatch: got {prev_hash!r}, expected {expected_prev!r}."
            )

        try:
            validate_discovery_id(ev["discovery_id"])
            if ev["event_type"] not in ALLOWED_EVENT_TYPES:
                errors.append(f"Event {idx} invalid event_type {ev['event_type']!r}.")
            validate_sha256_hex(ev["content_sha256"], "content_sha256")
            validate_timestamp_utc(ev["timestamp_utc"])
            actual_digest = validate_sha256_hex(ev["event_sha256"], "event_sha256")
        except CASError as exc:
            errors.append(f"Event {idx} schema error: {exc}")
            return False, errors

        if not isinstance(ev["payload"], dict):
            errors.append(f"Event {idx} payload must be a JSON object.")
            return False, errors

        recomputed = compute_event_sha256(ev)
        if not hmac.compare_digest(actual_digest, recomputed):
            errors.append(
                f"Event {idx} event_sha256 mismatch: recorded {actual_digest}, recomputed {recomputed}."
            )

        expected_prev = actual_digest

    return (len(errors) == 0), errors


def verify_prefix_consistency(
    old_events: Sequence[dict[str, Any]],
    new_events: Sequence[dict[str, Any]],
) -> tuple[bool, list[str]]:
    """Fail closed if `new_events` truncates, rewrites, reorders, or alters `old_events`."""
    errors: list[str] = []
    ok_old, errs_old = verify_hash_chain(old_events)
    if not ok_old:
        errors.extend(f"old log: {e}" for e in errs_old)
    ok_new, errs_new = verify_hash_chain(new_events)
    if not ok_new:
        errors.extend(f"new log: {e}" for e in errs_new)
    if errors:
        return False, errors

    if len(new_events) < len(old_events):
        errors.append(
            f"Log truncated: old length {len(old_events)} > new length {len(new_events)}."
        )
        return False, errors

    for i, (old_ev, new_ev) in enumerate(zip(old_events, new_events), start=1):
        if old_ev["event_sha256"] != new_ev["event_sha256"]:
            errors.append(
                f"History rewrite at seq {i}: old event_sha256 {old_ev['event_sha256']} != "
                f"new event_sha256 {new_ev['event_sha256']}."
            )
        elif canonical_json_bytes(old_ev) != canonical_json_bytes(new_ev):
            errors.append(f"Canonical event bytes differ at seq {i}.")

    return (len(errors) == 0), errors
