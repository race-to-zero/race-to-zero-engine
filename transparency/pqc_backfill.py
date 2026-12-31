#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Append-only Merkle backfill & checkpoint builder over canonical `events/ledger.jsonl`.

Reuses RFC 6962-style Merkle hashing from `transparency.log`. Never rewrites
historical records and never fabricates missing historical signatures.
Explicitly separates original `hybrid-ed25519-ml-dsa-65` receipts from
non-receipt registry/alpha events.
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

from .log import compute_merkle_root

BACKFILL_SCHEMA = "rtz-transparency-backfill-v1"


class BackfillError(ValueError):
    """Raised on corrupted, duplicate, or inconsistent historical ledger records."""


def _leaf_bytes(raw_line: str) -> bytes:
    return raw_line.encode("utf-8")


def build_ledger_backfill(
    ledger_lines: Sequence[str],
    *,
    previous_root: str | None = None,
    previous_tree_size: int = 0,
) -> dict[str, Any]:
    """Compute canonical append-only Merkle root & honest provenance breakdown."""
    leaves: list[bytes] = []
    seen_event_ids: set[str] = set()
    by_origin_class: Counter[str] = Counter()
    by_sig_alg: Counter[str] = Counter()

    for idx, raw in enumerate(ledger_lines, start=1):
        line = raw.strip()
        if not line:
            continue
        try:
            ev = json.loads(line)
        except json.JSONDecodeError as exc:
            raise BackfillError(f"Corrupted JSON on ledger line {idx}: {exc}") from exc
        if not isinstance(ev, Mapping):
            raise BackfillError(f"Ledger line {idx} is not a JSON object.")
        eid = ev.get("event_id")
        if isinstance(eid, str) and eid:
            if eid in seen_event_ids:
                raise BackfillError(f"Duplicate event_id {eid!r} on ledger line {idx}.")
            seen_event_ids.add(eid)
        sig_alg = ev.get("receipt_signature_algorithm") or ev.get("signature_algorithm")
        if isinstance(sig_alg, str) and sig_alg.strip():
            by_sig_alg[sig_alg.strip()] += 1
            if sig_alg.strip() == "hybrid-ed25519-ml-dsa-65":
                by_origin_class["original_hybrid_receipt"] += 1
            else:
                by_origin_class["other_signed_event"] += 1
        else:
            by_sig_alg["none"] += 1
            by_origin_class["non_receipt_historical_event"] += 1
        leaves.append(_leaf_bytes(line))

    tree_size = len(leaves)
    if tree_size < previous_tree_size:
        raise BackfillError(
            f"Rollback detected: tree_size decreased ({tree_size} < {previous_tree_size})."
        )
    if previous_root is not None and previous_tree_size > 0:
        prefix_root = compute_merkle_root(leaves[:previous_tree_size])
        if prefix_root != previous_root:
            raise BackfillError(
                f"Conflicting history detected at prefix size {previous_tree_size}: "
                f"{prefix_root} != expected {previous_root}."
            )

    root_hex = compute_merkle_root(leaves) if leaves else hashlib.sha256(b"").hexdigest()
    return {
        "schema_version": BACKFILL_SCHEMA,
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "signature_status": "unsigned_backfill_pending_root_ceremony",
        "fabricates_historical_signatures": False,
        "tree_size": tree_size,
        "merkle_root_sha256": root_hex,
        "prefix_consistency_verified": previous_root is not None and previous_tree_size > 0,
        "provenance_breakdown": dict(sorted(by_origin_class.items())),
        "signature_algorithms": dict(sorted(by_sig_alg.items())),
    }


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Build append-only transparency Merkle backfill from events/ledger.jsonl.")
    p.add_argument("--ledger", required=True)
    p.add_argument("--prev-root", default=None)
    p.add_argument("--prev-size", type=int, default=0)
    args = p.parse_args(argv)
    lines = Path(args.ledger).read_text(encoding="utf-8").splitlines()
    try:
        out = build_ledger_backfill(lines, previous_root=args.prev_root, previous_tree_size=args.prev_size)
    except BackfillError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
