# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""C2SP tlog-checkpoint creation, Ed25519/ML-DSA-65/hybrid verification, and split-view detection.

Checkpoint format (supports multi-line hybrid Ed25519 + NIST FIPS 204 ML-DSA-65 signatures):
    race-to-zero.github.io/transparency/v1
    <tree_size>
    <base64_merkle_root_sha256>
    timestamp=<iso_utc>
    head_event_sha256=<hex>

    — <ed25519_key_id> <base64_ed25519_sig>
    — <ml_dsa_65_key_id> <base64_ml_dsa_65_sig>

Signed bytes are strictly the header block through the trailing newline of
`head_event_sha256=<hex>\n` (C2SP signed-note separation by one blank line).
"""

from __future__ import annotations

import base64
import binascii
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from . import TRANSPARENCY_ORIGIN
from .cas import CASError, validate_sha256_hex, validate_timestamp_utc
from .log import EMPTY_TREE_ROOT, ZERO_HASH, events_merkle_root, verify_hash_chain
from .signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    ML_DSA_65_REQUIRED_MSG,
    SigningError,
    normalize_algorithm,
    resolve_signing_key,
    sign_bytes,
    supports_ml_dsa_65,
    verify_signature,
)

_SIG_PREFIX = "— "  # U+2014 EM DASH followed by single ASCII space.


class CheckpointError(ValueError):
    """Raised when a checkpoint file is malformed."""


@dataclass(frozen=True)
class Checkpoint:
    origin: str
    tree_size: int
    root_hash_b64: str
    root_hash_hex: str
    timestamp_utc: str
    head_event_sha256: str
    signatures: tuple[tuple[str, str], ...]
    raw_body: str


def create_checkpoint(
    events: Sequence[dict[str, Any]],
    timestamp_utc: str,
    *,
    private_key_path: Path | None = None,
    key_id: str | None = None,
    algorithm: str = ALG_ED25519,
    pq_private_key_path: Path | None = None,
    pq_key_id: str | None = None,
    signers: Sequence[tuple[str, Path, str]] | None = None,
    origin: str = TRANSPARENCY_ORIGIN,
) -> str:
    """Build a C2SP tlog-checkpoint string (unsigned genesis, single-sig, or multi-line hybrid)."""
    validate_timestamp_utc(timestamp_utc)
    if events:
        ok, errors = verify_hash_chain(events)
        if not ok:
            raise CheckpointError(
                "Cannot checkpoint invalid event log: " + "; ".join(errors)
            )
    tree_size = len(events)
    root_hex = events_merkle_root(events)
    root_b64 = base64.b64encode(bytes.fromhex(root_hex)).decode("ascii")
    head_hex = events[-1]["event_sha256"] if events else ZERO_HASH

    raw_body = (
        f"{origin}\n"
        f"{tree_size}\n"
        f"{root_b64}\n"
        f"timestamp={timestamp_utc}\n"
        f"head_event_sha256={head_hex}\n"
    )

    body_bytes = raw_body.encode("utf-8")
    sig_lines: list[str] = []

    if signers is not None:
        for s_key_id, s_priv, s_alg in signers:
            sig = sign_bytes(body_bytes, s_priv, algorithm=s_alg)
            sig_lines.append(f"{_SIG_PREFIX}{s_key_id} {base64.b64encode(sig).decode('ascii')}")
    elif private_key_path is not None or key_id is not None or pq_private_key_path is not None or pq_key_id is not None:
        alg = normalize_algorithm(algorithm)
        if alg == ALG_HYBRID:
            if private_key_path is None or key_id is None or pq_private_key_path is None or pq_key_id is None:
                raise CheckpointError(
                    "Hybrid checkpoint requires both Ed25519 (private_key_path, key_id) "
                    "and ML-DSA-65 (pq_private_key_path, pq_key_id)."
                )
            ed_sig = sign_bytes(body_bytes, private_key_path, algorithm=ALG_ED25519)
            pq_sig = sign_bytes(body_bytes, pq_private_key_path, algorithm=ALG_ML_DSA_65)
            sig_lines.append(f"{_SIG_PREFIX}{key_id} {base64.b64encode(ed_sig).decode('ascii')}")
            sig_lines.append(f"{_SIG_PREFIX}{pq_key_id} {base64.b64encode(pq_sig).decode('ascii')}")
        else:
            if private_key_path is None or key_id is None:
                raise CheckpointError(
                    "private_key_path and key_id must both be provided or both omitted."
                )
            sig = sign_bytes(body_bytes, private_key_path, algorithm=alg)
            sig_lines.append(f"{_SIG_PREFIX}{key_id} {base64.b64encode(sig).decode('ascii')}")

    if sig_lines:
        return raw_body + "\n" + "\n".join(sig_lines) + "\n"
    return raw_body


def parse_checkpoint(text: str) -> Checkpoint:
    """Parse and structurally validate a C2SP tlog-checkpoint string."""
    if not isinstance(text, str) or not text.strip():
        raise CheckpointError("Checkpoint text is empty.")

    lines = text.splitlines()
    if len(lines) < 5:
        raise CheckpointError(
            f"Checkpoint requires at least 5 header lines (got {len(lines)})."
        )

    origin = lines[0]
    if origin != TRANSPARENCY_ORIGIN:
        raise CheckpointError(
            f"Unexpected checkpoint origin {origin!r}; expected {TRANSPARENCY_ORIGIN!r}."
        )

    raw_size = lines[1]
    if not raw_size.isdigit() or (len(raw_size) > 1 and raw_size.startswith("0")):
        raise CheckpointError(f"Invalid checkpoint tree_size: {raw_size!r}.")
    tree_size = int(raw_size)

    root_b64 = lines[2]
    try:
        root_bytes = base64.b64decode(root_b64.encode("ascii"), validate=True)
    except (UnicodeEncodeError, binascii.Error, ValueError) as exc:
        raise CheckpointError(f"Invalid base64 Merkle root: {exc}") from exc
    if len(root_bytes) != 32:
        raise CheckpointError(f"Merkle root must decode to 32 bytes (got {len(root_bytes)}).")
    root_hex = root_bytes.hex()

    if not lines[3].startswith("timestamp="):
        raise CheckpointError(f"Expected 'timestamp=...' on line 4, got {lines[3]!r}.")
    timestamp_utc = lines[3][len("timestamp="):]
    try:
        validate_timestamp_utc(timestamp_utc, "checkpoint timestamp")
    except CASError as exc:
        raise CheckpointError(str(exc)) from exc

    if not lines[4].startswith("head_event_sha256="):
        raise CheckpointError(
            f"Expected 'head_event_sha256=...' on line 5, got {lines[4]!r}."
        )
    head_hex = lines[4][len("head_event_sha256="):]
    try:
        validate_sha256_hex(head_hex, "head_event_sha256")
    except CASError as exc:
        raise CheckpointError(str(exc)) from exc

    raw_body = "\n".join(lines[:5]) + "\n"

    signatures: list[tuple[str, str]] = []
    if len(lines) > 5:
        if lines[5] != "":
            raise CheckpointError("Expected blank separator line before checkpoint signatures.")
        for sig_line in lines[6:]:
            if not sig_line:
                continue
            if not sig_line.startswith(_SIG_PREFIX):
                raise CheckpointError(f"Malformed checkpoint signature line: {sig_line!r}.")
            parts = sig_line[len(_SIG_PREFIX):].split(" ")
            if len(parts) != 2 or not parts[0] or not parts[1]:
                raise CheckpointError(f"Malformed checkpoint signature fields: {sig_line!r}.")
            signatures.append((parts[0], parts[1]))

    return Checkpoint(
        origin=origin,
        tree_size=tree_size,
        root_hash_b64=root_b64,
        root_hash_hex=root_hex,
        timestamp_utc=timestamp_utc,
        head_event_sha256=head_hex,
        signatures=tuple(signatures),
        raw_body=raw_body,
    )


def verify_checkpoint(
    text: str,
    keyring: dict[str, Any] | None = None,
    *,
    require_signature: bool = True,
    require_hybrid: bool = False,
) -> tuple[bool, Checkpoint | None, list[str]]:
    """Validate structure, genesis invariants, and ALL attached Ed25519/ML-DSA-65 signatures.

    Fails closed if any attached signature uses `ML-DSA-65` and local OpenSSL
    lacks NIST FIPS 204 support (`ML_DSA_65_REQUIRED_MSG`).
    """
    errors: list[str] = []
    try:
        cp = parse_checkpoint(text)
    except CheckpointError as exc:
        return False, None, [str(exc)]

    if cp.tree_size == 0:
        if cp.root_hash_hex != EMPTY_TREE_ROOT:
            errors.append(
                f"Genesis checkpoint (tree_size=0) root must equal EMPTY_TREE_ROOT ({EMPTY_TREE_ROOT})."
            )
        if cp.head_event_sha256 != ZERO_HASH:
            errors.append(
                f"Genesis checkpoint (tree_size=0) head_event_sha256 must equal {ZERO_HASH}."
            )

    if not cp.signatures:
        if require_signature or require_hybrid:
            errors.append("Checkpoint is unsigned (no signature line present).")
        return (len(errors) == 0), cp, errors

    if keyring is None:
        errors.append("Cannot verify checkpoint signatures without a public keyring.")
        return False, cp, errors

    body_bytes = cp.raw_body.encode("utf-8")
    valid_algs: set[str] = set()
    seen_keys: set[str] = set()
    valid_sigs = 0

    for key_id, sig_b64 in cp.signatures:
        if key_id in seen_keys:
            errors.append(f"Duplicate checkpoint signature for key '{key_id}'.")
            continue
        seen_keys.add(key_id)

        try:
            key_entry = resolve_signing_key(keyring, key_id, "checkpoint_signer")
        except SigningError as exc:
            errors.append(f"Checkpoint signer rejected: {exc}")
            continue

        alg = normalize_algorithm(key_entry["algorithm"])
        if alg == ALG_ML_DSA_65 and not supports_ml_dsa_65():
            errors.append(f"Checkpoint signer '{key_id}': {ML_DSA_65_REQUIRED_MSG}")
            continue

        try:
            sig_bytes = base64.b64decode(sig_b64.encode("ascii"), validate=True)
        except (UnicodeEncodeError, binascii.Error, ValueError):
            errors.append(f"Checkpoint signature for '{key_id}' is invalid base64.")
            continue

        try:
            ok = verify_signature(body_bytes, sig_bytes, key_entry["public_key_pem"], algorithm=alg)
        except SigningError as exc:
            errors.append(f"Checkpoint signature check error for '{key_id}': {exc}")
            continue

        if not ok:
            errors.append(f"Checkpoint {alg} signature invalid for key '{key_id}'.")
        else:
            valid_sigs += 1
            valid_algs.add(alg)

    if require_signature and valid_sigs == 0 and not errors:
        errors.append("No valid checkpoint signature found.")
    if require_hybrid and not ({ALG_ED25519, ALG_ML_DSA_65}.issubset(valid_algs)):
        errors.append(
            "Hybrid checkpoint requires valid signatures from BOTH Ed25519 and ML-DSA-65 keys."
        )

    return (len(errors) == 0), cp, errors


def detect_history_rewrite(
    old_cp_text: str,
    new_cp_text: str,
    events: Sequence[dict[str, Any]] | None = None,
    keyring: dict[str, Any] | None = None,
    *,
    require_signature: bool = True,
    require_hybrid: bool = False,
) -> tuple[bool, list[str]]:
    """Fail closed on non-monotonic size, split-view root, or event-prefix mismatch."""
    errors: list[str] = []

    ok_old, old_cp, errs_old = verify_checkpoint(
        old_cp_text,
        keyring=keyring,
        require_signature=require_signature,
        require_hybrid=require_hybrid,
    )
    if not ok_old or old_cp is None:
        errors.extend(f"old checkpoint: {e}" for e in errs_old)

    ok_new, new_cp, errs_new = verify_checkpoint(
        new_cp_text,
        keyring=keyring,
        require_signature=require_signature,
        require_hybrid=require_hybrid,
    )
    if not ok_new or new_cp is None:
        errors.extend(f"new checkpoint: {e}" for e in errs_new)

    if old_cp is None or new_cp is None:
        return False, errors

    if new_cp.tree_size < old_cp.tree_size:
        errors.append(
            f"Non-monotonic checkpoint size: old tree_size={old_cp.tree_size} > "
            f"new tree_size={new_cp.tree_size}."
        )

    if new_cp.tree_size == old_cp.tree_size:
        if new_cp.root_hash_hex != old_cp.root_hash_hex:
            errors.append(
                f"Split-view detected at tree_size={old_cp.tree_size}: "
                f"old root {old_cp.root_hash_hex} != new root {new_cp.root_hash_hex}."
            )
        if new_cp.head_event_sha256 != old_cp.head_event_sha256:
            errors.append(
                f"Head event mismatch at tree_size={old_cp.tree_size}: "
                f"old head {old_cp.head_event_sha256} != new head {new_cp.head_event_sha256}."
            )

    if events is not None:
        ok_chain, chain_errs = verify_hash_chain(events)
        if not ok_chain:
            errors.extend(f"event log: {e}" for e in chain_errs)
        else:
            if len(events) < new_cp.tree_size:
                errors.append(
                    f"Event log shorter than new checkpoint: len={len(events)} < "
                    f"tree_size={new_cp.tree_size}."
                )
            elif len(events) < old_cp.tree_size:
                errors.append(
                    f"Event log shorter than old checkpoint: len={len(events)} < "
                    f"tree_size={old_cp.tree_size}."
                )
            else:
                old_prefix = events[: old_cp.tree_size]
                old_root = events_merkle_root(old_prefix)
                old_head = old_prefix[-1]["event_sha256"] if old_prefix else ZERO_HASH
                if old_root != old_cp.root_hash_hex:
                    errors.append(
                        f"History rewrite detected against old checkpoint (size={old_cp.tree_size}): "
                        f"log prefix root {old_root} != checkpoint root {old_cp.root_hash_hex}."
                    )
                if old_head != old_cp.head_event_sha256:
                    errors.append(
                        f"Head rewrite detected against old checkpoint (size={old_cp.tree_size}): "
                        f"log prefix head {old_head} != checkpoint head {old_cp.head_event_sha256}."
                    )

                new_prefix = events[: new_cp.tree_size]
                new_root = events_merkle_root(new_prefix)
                new_head = new_prefix[-1]["event_sha256"] if new_prefix else ZERO_HASH
                if new_root != new_cp.root_hash_hex:
                    errors.append(
                        f"History mismatch against new checkpoint (size={new_cp.tree_size}): "
                        f"log prefix root {new_root} != checkpoint root {new_cp.root_hash_hex}."
                    )
                if new_head != new_cp.head_event_sha256:
                    errors.append(
                        f"Head mismatch against new checkpoint (size={new_cp.tree_size}): "
                        f"log prefix head {new_head} != checkpoint head {new_cp.head_event_sha256}."
                    )

    return (len(errors) == 0), errors
