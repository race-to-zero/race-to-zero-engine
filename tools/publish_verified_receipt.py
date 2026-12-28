#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Verify a signed hybrid PQ receipt and idempotently append to events/ledger.jsonl.

Pure Python 3.12+ stdlib. Enforces:
- Strict bounded dispatch inputs (`pr_number`, `pr_head_sha`, `submission_id`,
  `race_id`, `spec_version`, `receipt_json_b64`).
- Mandatory post-quantum hybrid signing (`hybrid-ed25519-ml-dsa-65`) verified via
  `transparency.signing.verify_receipt_signature(receipt, keyring, "verifier")`.
- Top-level `rtz-verification-receipt-v1` field bindings (matching
  `transparency.signing.build_verification_receipt()` — never `receipt["payload"]`).
- Clean-room open-race clearance (`N03 v2`, `O02 v1` only; rejects `M03`/`gm` & drafts).
- Strict improvement against current incumbent (no ties / no regressions / no duplicates).
- Authenticated positive numeric GitHub owner ID (never fabricated!).
"""

from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Mapping

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.provenance.validator import get_cleared_clean_room_specs
from tools.identity import IdentityError, normalize_owner_id
from tools.scoring import (
    ALLOWED_REVALIDATION_AXIOMS,
    EVENT_SCHEMA_VERSION,
    load_events_jsonl,
    replay_events,
    write_events_jsonl,
)
from transparency.cas import CASError, parse_strict_json_bytes
from transparency.signing import (
    ALG_HYBRID,
    VERIFICATION_RECEIPT_VERSION,
    load_keyring,
    verify_receipt_signature,
)

DEFAULT_KEYRING_PATH = REPO_ROOT / "transparency" / "keyring.json"
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"

_PR_RE = re.compile(r"^[1-9][0-9]{0,8}$")
_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_SUB_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,63}$")
_RACE_ID_RE = re.compile(r"^[A-Z][0-9]{2}$")
_VER_RE = re.compile(r"^[1-9][0-9]{0,2}$")
_HANDLE_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")
_MAX_B64_BYTES = 65_536
_MAX_RECEIPT_BYTES = 32_768


class PublishReceiptError(ValueError):
    """Raised when a receipt or dispatch input fails fail-closed verification."""


def _parse_assumptions(raw_list: Any) -> dict[str, str]:
    if not isinstance(raw_list, list):
        raise PublishReceiptError("receipt.assumptions must be a list of 'key=value' strings.")
    parsed: dict[str, str] = {}
    for item in raw_list:
        if not isinstance(item, str) or "=" not in item:
            continue
        k, v = item.split("=", 1)
        key = k.strip()
        if key in parsed:
            raise PublishReceiptError(f"Duplicate assumption key in receipt: {key!r}.")
        parsed[key] = v.strip()
    return parsed


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def verify_and_append_receipt(
    *,
    pr_number: int | str,
    pr_head_sha: str,
    submission_id: str,
    race_id: str,
    spec_version: int | str,
    receipt_json_b64: str,
    owner_id: int | str | None = None,
    owner_handle: str | None = None,
    keyring_path: Path = DEFAULT_KEYRING_PATH,
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    snapshot_path: Path = DEFAULT_SNAPSHOT_PATH,
    recorded_at_utc: str | None = None,
) -> dict[str, Any]:
    """Validate a signed hybrid PQ receipt and idempotently append to `ledger_path`."""
    pr_str = str(pr_number).strip()
    head_sha = str(pr_head_sha).strip().lower()
    sub_id = str(submission_id).strip()
    rid = str(race_id).strip()
    ver_str = str(spec_version).strip()
    b64_str = str(receipt_json_b64).strip()

    if isinstance(pr_number, bool) or not _PR_RE.match(pr_str):
        raise PublishReceiptError(f"Invalid pr_number: {pr_number!r}")
    if not _SHA40_RE.match(head_sha):
        raise PublishReceiptError(f"Invalid pr_head_sha: {pr_head_sha!r}")
    if not _SUB_ID_RE.match(sub_id):
        raise PublishReceiptError(f"Invalid submission_id: {submission_id!r}")
    if not _RACE_ID_RE.match(rid):
        raise PublishReceiptError(f"Invalid race_id: {race_id!r}")
    if isinstance(spec_version, bool) or not _VER_RE.match(ver_str):
        raise PublishReceiptError(f"Invalid spec_version: {spec_version!r}")
    if not b64_str or len(b64_str) > _MAX_B64_BYTES:
        raise PublishReceiptError("receipt_json_b64 is empty or exceeds 64 KiB cap.")

    pr_num = int(pr_str)
    spec_ver = int(ver_str)

    # 1. Enforce clean-room licence clearance + live open snapshot gate.
    cleared = get_cleared_clean_room_specs()
    if (rid, spec_ver) not in cleared:
        raise PublishReceiptError(
            f"Race ({rid}, v{spec_ver}) is not cleared in clean_room_self_contained_specs."
        )
    if not snapshot_path.is_file():
        raise PublishReceiptError(f"Production snapshot missing: {snapshot_path}")
    snap_bytes = snapshot_path.read_bytes()
    if len(snap_bytes) > 1_048_576:
        raise PublishReceiptError("Production snapshot exceeds 1 MiB cap.")
    snapshot = parse_strict_json_bytes(snap_bytes)
    if not isinstance(snapshot, dict):
        raise PublishReceiptError("Production snapshot root must be a JSON object.")
    if snapshot.get("fixture_mode") != "production":
        raise PublishReceiptError("Refusing to publish against non-production snapshot.")
    if snapshot.get("intake_paused") is not False:
        raise PublishReceiptError("intake_paused is true; refusing to publish competitive event.")

    open_race = next(
        (
            r
            for r in snapshot.get("open_races", [])
            if isinstance(r, Mapping)
            and r.get("id") == rid
            and r.get("spec_version") == spec_ver
            and r.get("status") == "open"
            and r.get("record_enabled") is True
        ),
        None,
    )
    if open_race is None:
        raise PublishReceiptError(f"Race ({rid}, v{spec_ver}) is not currently open in snapshot.")

    # 2. Decode & strictly parse receipt JSON (reject duplicate keys / NaN / Infinity).
    try:
        receipt_bytes = base64.b64decode(b64_str.encode("ascii"), validate=True)
    except Exception as exc:
        raise PublishReceiptError(f"receipt_json_b64 is not valid base64: {exc}") from exc
    if len(receipt_bytes) > _MAX_RECEIPT_BYTES:
        raise PublishReceiptError("Decoded receipt exceeds 32 KiB cap.")
    try:
        receipt = parse_strict_json_bytes(receipt_bytes)
    except CASError as exc:
        raise PublishReceiptError(f"Invalid receipt JSON: {exc}") from exc
    if not isinstance(receipt, dict):
        raise PublishReceiptError("Receipt root must be a JSON object.")

    # 3. Verify mandatory hybrid PQ signature via real transparency.signing API.
    if receipt.get("receipt_version") != VERIFICATION_RECEIPT_VERSION:
        raise PublishReceiptError(
            f"Unsupported receipt_version: {receipt.get('receipt_version')!r}"
        )
    if receipt.get("dimension") != "mathematical_correctness":
        raise PublishReceiptError(f"Unsupported receipt dimension: {receipt.get('dimension')!r}")
    sig_block = receipt.get("signature")
    if not isinstance(sig_block, dict) or sig_block.get("algorithm") != ALG_HYBRID:
        raise PublishReceiptError("Only hybrid-ed25519-ml-dsa-65 receipts are accepted.")

    keyring = load_keyring(keyring_path)
    sig_ok, sig_err = verify_receipt_signature(receipt, keyring, "verifier")
    if sig_ok is not True:
        raise PublishReceiptError(f"Hybrid PQ receipt verification failed: {sig_err}")

    # 4. Validate top-level receipt fields (NO receipt["payload"] indirection!).
    if receipt.get("race_id") != rid or receipt.get("spec_version") != spec_ver:
        raise PublishReceiptError(
            f"Receipt race/version ({receipt.get('race_id')}, v{receipt.get('spec_version')}) "
            f"does not match dispatch inputs ({rid}, v{spec_ver})."
        )
    if isinstance(receipt.get("spec_version"), bool):
        raise PublishReceiptError("receipt.spec_version must be an integer, not bool.")
    expected_discovery_id = f"RTZ-{pr_num:06d}"
    if receipt.get("discovery_id") != expected_discovery_id:
        raise PublishReceiptError(
            f"Receipt discovery_id {receipt.get('discovery_id')!r} != expected {expected_discovery_id!r}."
        )
    if receipt.get("accepted") is not True:
        raise PublishReceiptError("Receipt accepted flag is not true.")
    cost = receipt.get("cost")
    if isinstance(cost, bool) or not isinstance(cost, int) or cost < 0:
        raise PublishReceiptError(f"Receipt cost must be a non-negative int, got {cost!r}.")
    theorem = receipt.get("theorem")
    if not isinstance(theorem, str) or not theorem.strip():
        raise PublishReceiptError("Receipt missing non-empty theorem string.")
    axioms = receipt.get("axioms")
    if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
        raise PublishReceiptError("Receipt axioms must be a list of strings.")
    disallowed_axioms = sorted(set(axioms) - ALLOWED_REVALIDATION_AXIOMS)
    if disallowed_axioms:
        raise PublishReceiptError(f"Disallowed Lean axioms in receipt: {disallowed_axioms}")

    assumptions = _parse_assumptions(receipt.get("assumptions"))
    if assumptions.get("pr_number") != pr_str:
        raise PublishReceiptError(
            f"Receipt assumption pr_number={assumptions.get('pr_number')!r} != {pr_str!r}."
        )
    if assumptions.get("pr_head_sha", "").lower() != head_sha:
        raise PublishReceiptError(
            f"Receipt assumption pr_head_sha={assumptions.get('pr_head_sha')!r} != {head_sha!r}."
        )
    if assumptions.get("strict_improvement") != "True":
        raise PublishReceiptError("Receipt assumption strict_improvement must be 'True'.")

    # 5. Authenticated numeric GitHub owner ID (from explicit arg or receipt assumptions; never fabricated!).
    eff_owner_raw = owner_id if owner_id is not None else assumptions.get("author_id")
    if eff_owner_raw is None or str(eff_owner_raw).strip() == "":
        raise PublishReceiptError(
            "Authenticated numeric GitHub owner_id is required (--owner-id or receipt author_id)."
        )
    try:
        eff_owner_id = int(normalize_owner_id(eff_owner_raw))
    except IdentityError as exc:
        raise PublishReceiptError(f"Invalid owner_id: {exc}") from exc

    eff_handle = (owner_handle or assumptions.get("author_login") or f"user-{eff_owner_id}").strip()
    if not _HANDLE_RE.match(eff_handle):
        raise PublishReceiptError(f"Invalid owner_handle: {eff_handle!r}")

    # 6. Load existing append-only ledger & enforce idempotency + strict improvement.
    existing = load_events_jsonl(ledger_path) if ledger_path.exists() else []
    event_id = f"evt-pr-{pr_num}-{head_sha[:12]}"
    entry_id = f"E-{rid}-v{spec_ver}-PR{pr_num}"
    for ev in existing:
        if ev.get("event_id") == event_id or ev.get("entry_id") == entry_id:
            return {
                "ok": True,
                "status": "duplicate_noop",
                "appended": False,
                "event_id": event_id,
                "entry_id": entry_id,
                "race_id": rid,
                "spec_version": spec_ver,
                "cost": cost,
            }

    prior_replay = replay_events(existing, mode="production") if existing else None
    parent_id: str | None = None
    baseline_cost = int(open_race["baseline_cost"])
    incumbent_cost = baseline_cost
    if prior_replay is not None:
        inc = prior_replay.incumbents.get((rid, spec_ver))
        if inc is not None:
            incumbent_cost = int(inc["work_cost"])
            parent_id = str(inc["entry_id"])
    if cost >= incumbent_cost:
        raise PublishReceiptError(
            f"No strict improvement: receipt cost {cost} is not < incumbent {incumbent_cost}."
        )

    ts = str(recorded_at_utc or receipt.get("timestamp_utc") or _utc_now())
    new_events = list(existing)

    has_race_reg = any(
        ev.get("type") == "race_registered"
        and ev.get("race_id") == rid
        and ev.get("spec_version") == spec_ver
        for ev in existing
    )
    if not has_race_reg:
        new_events.append(
            {
                "schema_version": EVENT_SCHEMA_VERSION,
                "event_id": f"evt-race-{rid}-v{spec_ver}",
                "type": "race_registered",
                "race_id": rid,
                "spec_version": spec_ver,
                "work_unit": str(open_race["work_unit"]),
                "baseline_cost": baseline_cost,
                "baseline_plan_digest": "0" * 64,
                "require_backward": False,
                "recorded_at": str(open_race.get("approved_at") or ts),
                "metadata": {
                    "licence_hold_gm": False,
                    "source": "clean_room_apache2",
                },
            }
        )

    plan_digest = str(receipt.get("canonical_plan_sha256") or receipt["source_sha256"])
    new_events.append(
        {
            "schema_version": EVENT_SCHEMA_VERSION,
            "event_id": event_id,
            "type": "plan_evaluated",
            "entry_id": entry_id,
            "race_id": rid,
            "spec_version": spec_ver,
            "parent_id": parent_id,
            "owner_id": eff_owner_id,
            "owner_handle": eff_handle,
            "agent_id": "",
            "agent_name": "",
            "slot": 1,
            "authorship_mode": "human",
            "work_cost": cost,
            "metric_unit": str(open_race["work_unit"]),
            "plan_digest": plan_digest,
            "source_sha256": str(receipt["source_sha256"]),
            "submission_id": sub_id,
            "pr_number": pr_num,
            "pr_head_sha": head_sha,
            "discovery_id": expected_discovery_id,
            "theorem": theorem,
            "lean_version": str(receipt.get("lean_version") or "unknown"),
            "axioms": sorted(set(axioms)),
            "proof_verified": True,
            "backward_verified": False,
            "precision_matched": True,
            "all_cases_present": True,
            "zero_threshold_valid": True,
            "receipt_signature_algorithm": ALG_HYBRID,
            "is_fixture": False,
            "recorded_at": ts,
        }
    )

    # Verify full replay before persisting!
    replay_events(new_events, mode="production")
    write_events_jsonl(ledger_path, new_events)

    return {
        "ok": True,
        "status": "appended",
        "appended": True,
        "event_id": event_id,
        "entry_id": entry_id,
        "discovery_id": expected_discovery_id,
        "race_id": rid,
        "spec_version": spec_ver,
        "cost": cost,
        "incumbent_before": incumbent_cost,
        "parent_id": parent_id,
        "owner_id": eff_owner_id,
        "owner_handle": eff_handle,
        "signature_algorithm": ALG_HYBRID,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify a hybrid-ed25519-ml-dsa-65 receipt and append to events/ledger.jsonl."
    )
    parser.add_argument("--pr-number", required=True)
    parser.add_argument("--pr-head-sha", required=True)
    parser.add_argument("--submission-id", required=True)
    parser.add_argument("--race-id", required=True)
    parser.add_argument("--spec-version", required=True)
    parser.add_argument("--receipt-b64-env", default="INPUT_RECEIPT_B64")
    parser.add_argument("--owner-id", default=None)
    parser.add_argument("--owner-handle", default=None)
    parser.add_argument("--keyring", type=Path, default=DEFAULT_KEYRING_PATH)
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    parser.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT_PATH)
    args = parser.parse_args(argv)

    b64_val = os.environ.get(args.receipt_b64_env, "")
    res = verify_and_append_receipt(
        pr_number=args.pr_number,
        pr_head_sha=args.pr_head_sha,
        submission_id=args.submission_id,
        race_id=args.race_id,
        spec_version=args.spec_version,
        receipt_json_b64=b64_val,
        owner_id=args.owner_id,
        owner_handle=args.owner_handle,
        keyring_path=args.keyring,
        ledger_path=args.ledger,
        snapshot_path=args.snapshot,
    )
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
