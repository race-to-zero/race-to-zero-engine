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
from tools.identity import (
    BIRD_NAMES,
    DEFAULT_CANONICAL_IDENTITIES_PATH,
    IdentityError,
    IdentityRegistry,
    load_canonical_identity_map,
    normalize_owner_id,
)
from tools.optimality import VALID_BOUND_STRATEGIES, plan_atomic_retirement
from tools.scoring import (
    ALLOWED_REVALIDATION_AXIOMS,
    EVENT_SCHEMA_VERSION,
    assert_replay_invariants,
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
_SHA64_RE = re.compile(r"^[0-9a-f]{64}$")
_EXPECTED_VERIFIER_REPO_ID = "1515109377"
_SUB_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,63}$")
_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|(?:CL|AD|SP)[0-9]{2}|ML[0-9]{3})$")
_VER_RE = re.compile(r"^[1-9][0-9]{0,2}$")
_HANDLE_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")
_MAX_B64_BYTES = 65_536
_MAX_RECEIPT_BYTES = 32_768
_VALID_AUTHORSHIP_MODES: frozenset[str] = frozenset({"human", "ai_assisted", "agent"})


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


def _resolve_agent_slot_and_num_for_receipt(
    existing_events: list[dict[str, Any]],
    *,
    owner_id: int | str,
    owner_handle: str,
    authorship_mode: str,
    ts: str,
    requested_slot: int | None = None,
    request_new_slot: bool = False,
    preferred_agent_name: str | None = None,
    machine_label: str | None = None,
    device_fingerprint_sha256: str | None = None,
    identity_registry_path: Path | None = DEFAULT_CANONICAL_IDENTITIES_PATH,
) -> tuple[str, str, int]:
    """Assign/reuse persistent bird alias strictly bound to normalized string owner_id.

    Fixes the historic int-vs-str owner_id mismatch that caused ROBIN rollover.
    No agent identity inherits human security-reviewer privileges.
    """
    if authorship_mode != "agent":
        return "", "", 1
    norm_owner_id = normalize_owner_id(owner_id)
    canon = load_canonical_identity_map(identity_registry_path)
    slots_by_owner: dict[tuple[str, int], tuple[str, str]] = {}
    used_bird_names: set[str] = set(canon["allocated_names"])
    for (oid, snum), entry in canon["by_owner_slot"].items():
        if entry.get("status") == "retired":
            continue
        slots_by_owner[(oid, int(snum))] = (str(entry["agent_id"]), str(entry["agent_name"]))

    for ev in existing_events:
        if not isinstance(ev, Mapping):
            continue
        ev_type = ev.get("type")
        ev_oid_raw = ev.get("owner_id")
        if ev_oid_raw is None or str(ev_oid_raw).strip() == "":
            continue
        try:
            ev_oid = normalize_owner_id(ev_oid_raw)
        except IdentityError:
            continue
        if ev_type == "agent_identity_reconciled":
            try:
                ev_slot = int(ev.get("slot") or 1)
            except (TypeError, ValueError):
                ev_slot = 1
            ev_aid = str(ev.get("agent_id") or f"agt_{ev_oid}_s{ev_slot}").strip()
            ev_aname = str(ev.get("canonical_agent_name") or ev.get("agent_name") or "").strip().upper()
            if ev_aid and ev_aname:
                slots_by_owner[(ev_oid, ev_slot)] = (ev_aid, ev_aname)
                used_bird_names.add(ev_aname)
            continue
        ev_aid = str(ev.get("agent_id") or "").strip()
        ev_aname = str(ev.get("agent_name") or "").strip().upper()
        if not ev_aid:
            continue
        try:
            ev_slot = int(ev.get("slot") or 1)
        except (TypeError, ValueError):
            ev_slot = 1
        # Never overwrite an authoritative canonical/reconciled slot with a stale event.
        if (ev_oid, ev_slot) not in slots_by_owner:
            slots_by_owner[(ev_oid, ev_slot)] = (ev_aid, ev_aname or "Autonomous Agent")
        if ev_aname and (ev_oid, ev_slot) not in canon["by_owner_slot"]:
            used_bird_names.add(ev_aname)

    if requested_slot is not None and request_new_slot:
        raise PublishReceiptError("Cannot pass both requested_slot and request_new_slot=True.")

    if not request_new_slot:
        target_slot = 1 if requested_slot is None else int(requested_slot)
        if target_slot < 1:
            raise PublishReceiptError(f"Invalid requested_slot: {requested_slot!r}")
        if (norm_owner_id, target_slot) in slots_by_owner:
            aid, aname = slots_by_owner[(norm_owner_id, target_slot)]
            if preferred_agent_name and preferred_agent_name.strip().upper() != aname.upper():
                raise PublishReceiptError(
                    f"Slot {target_slot} for owner {norm_owner_id} is permanently bound to {aname}; cannot spoof {preferred_agent_name!r}."
                )
            return aid, aname, target_slot
        if target_slot > 1:
            raise PublishReceiptError(
                f"Slot {target_slot} does not exist for owner {norm_owner_id}; set request_new_slot=True to allocate."
            )

    existing_nums = [snum for (oid, snum) in slots_by_owner if oid == norm_owner_id]
    next_slot_num = (max(existing_nums) + 1) if existing_nums else 1
    raw_ts = ts[:-1] + "+00:00" if ts.endswith("Z") else ts
    try:
        dt = datetime.fromisoformat(raw_ts)
    except ValueError:
        dt = datetime.now(timezone.utc)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)

    registry = IdentityRegistry(bird_pool=list(BIRD_NAMES), hash_allocate=True)
    registry._allocated_names.update(used_bird_names)
    try:
        if next_slot_num > 1:
            # Seed slot 1 so resolve_or_assign(..., request_new_slot=True) allocates exact next_slot_num.
            owner_obj, _ = registry.resolve_or_assign(
                norm_owner_id, owner_handle, at=dt.astimezone(timezone.utc)
            )
            # Replace placeholder slot 1 with authoritative existing slot nums so max+1 == next_slot_num.
            owner_obj.slots.clear()
            for snum in existing_nums:
                aid, aname = slots_by_owner[(norm_owner_id, snum)]
                from tools.identity import AgentSlot
                slot_obj = AgentSlot(
                    agent_id=aid,
                    owner_id=norm_owner_id,
                    slot=snum,
                    agent_name=aname,
                    status="active",
                    assigned_at=ts,
                )
                owner_obj.slots[snum] = slot_obj
                registry._agents[aid] = slot_obj
            _, assigned = registry.resolve_or_assign(
                norm_owner_id,
                owner_handle,
                at=dt.astimezone(timezone.utc),
                request_new_slot=True,
                preferred_name=preferred_agent_name,
                machine_label=machine_label,
                device_fingerprint_sha256=device_fingerprint_sha256,
            )
        else:
            _, assigned = registry.resolve_or_assign(
                norm_owner_id,
                owner_handle,
                at=dt.astimezone(timezone.utc),
                preferred_name=preferred_agent_name,
                machine_label=machine_label,
                device_fingerprint_sha256=device_fingerprint_sha256,
            )
    except IdentityError as exc:
        raise PublishReceiptError(f"Agent identity allocation rejected: {exc}") from exc
    return assigned.agent_id, assigned.agent_name, assigned.slot


def _resolve_agent_slot_for_receipt(
    existing_events: list[dict[str, Any]],
    *,
    owner_id: int | str,
    owner_handle: str,
    authorship_mode: str,
    ts: str,
    requested_slot: int | None = None,
    request_new_slot: bool = False,
    preferred_agent_name: str | None = None,
    machine_label: str | None = None,
    device_fingerprint_sha256: str | None = None,
    identity_registry_path: Path | None = DEFAULT_CANONICAL_IDENTITIES_PATH,
) -> tuple[str, str]:
    """Backwards-compatible 2-tuple wrapper returning `(agent_id, agent_name)`."""
    aid, aname, _ = _resolve_agent_slot_and_num_for_receipt(
        existing_events,
        owner_id=owner_id,
        owner_handle=owner_handle,
        authorship_mode=authorship_mode,
        ts=ts,
        requested_slot=requested_slot,
        request_new_slot=request_new_slot,
        preferred_agent_name=preferred_agent_name,
        machine_label=machine_label,
        device_fingerprint_sha256=device_fingerprint_sha256,
        identity_registry_path=identity_registry_path,
    )
    return aid, aname


def verify_and_append_receipt(
    *,
    pr_number: int | str,
    pr_head_sha: str,
    submission_id: str,
    race_id: str,
    spec_version: int | str,
    receipt_json_b64: str,
    merge_commit_sha: str | None = None,
    require_merge_commit: bool = False,
    owner_id: int | str | None = None,
    owner_handle: str | None = None,
    keyring_path: Path = DEFAULT_KEYRING_PATH,
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    snapshot_path: Path = DEFAULT_SNAPSHOT_PATH,
    identity_registry_path: Path | None = DEFAULT_CANONICAL_IDENTITIES_PATH,
    requested_slot: int | None = None,
    request_new_slot: bool = False,
    preferred_agent_name: str | None = None,
    machine_label: str | None = None,
    device_fingerprint_sha256: str | None = None,
    recorded_at_utc: str | None = None,
    historical_recovery: bool = False,
) -> dict[str, Any]:
    """Validate a signed hybrid PQ receipt and idempotently append to `ledger_path`."""
    pr_str = str(pr_number).strip()
    head_sha = str(pr_head_sha).strip().lower()
    sub_id = str(submission_id).strip()
    rid = str(race_id).strip()
    ver_str = str(spec_version).strip()
    b64_str = str(receipt_json_b64).strip()
    merge_sha: str | None = None
    if merge_commit_sha is not None and str(merge_commit_sha).strip() != "":
        merge_sha = str(merge_commit_sha).strip().lower()
        if not _SHA40_RE.match(merge_sha):
            raise PublishReceiptError(f"Invalid merge_commit_sha: {merge_commit_sha!r}")
    elif require_merge_commit:
        raise PublishReceiptError("merge_commit_sha (40-char lowercase hex) is required.")
    if historical_recovery and not (require_merge_commit and merge_sha is not None):
        raise PublishReceiptError(
            "historical_recovery requires require_merge_commit=True and a valid 40-hex merge_commit_sha."
        )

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

    # 1. Enforce clean-room license clearance + live open snapshot gate.
    cleared = get_cleared_clean_room_specs()
    if (rid, spec_ver) not in cleared:
        raise PublishReceiptError(
            f"Race ({rid}, v{spec_ver}) is not cleared in clean_room_self_contained_specs."
        )
    if not snapshot_path.is_file():
        raise PublishReceiptError(f"Production snapshot missing: {snapshot_path}")
    snap_bytes = snapshot_path.read_bytes()
    if len(snap_bytes) > 8_388_608:
        raise PublishReceiptError("Production snapshot exceeds 8 MiB cap.")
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
    if receipt.get("source_kind") != "sbean":
        raise PublishReceiptError(
            f"Only source_kind='sbean' receipts are accepted for competitive publication "
            f"(got {receipt.get('source_kind')!r})."
        )
    if rid.startswith("OPT-") or receipt.get("sbean_kind") == "opt":
        raise PublishReceiptError(
            "Optimiser profile receipts (OPT-* / #@kind opt) cannot be published through the algorithm Lean ledger path."
        )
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
    if assumptions.get("verifier_repo_id") != _EXPECTED_VERIFIER_REPO_ID:
        raise PublishReceiptError(
            f"Receipt assumption verifier_repo_id={assumptions.get('verifier_repo_id')!r} "
            f"!= expected {_EXPECTED_VERIFIER_REPO_ID!r}."
        )
    verifier_commit_sha = assumptions.get("verifier_commit_sha", "").lower()
    if not _SHA40_RE.match(verifier_commit_sha):
        raise PublishReceiptError(
            f"Receipt assumption verifier_commit_sha must be 40-char hex, got {verifier_commit_sha!r}."
        )
    canonical_sbean_sha256 = assumptions.get("canonical_sbean_sha256", "").lower()
    if not _SHA64_RE.match(canonical_sbean_sha256):
        raise PublishReceiptError(
            f"Receipt assumption canonical_sbean_sha256 must be 64-char hex, got {canonical_sbean_sha256!r}."
        )
    lowered_ir_sha256 = assumptions.get("lowered_ir_sha256", "").lower()
    if not _SHA64_RE.match(lowered_ir_sha256):
        raise PublishReceiptError(
            f"Receipt assumption lowered_ir_sha256 must be 64-char hex, got {lowered_ir_sha256!r}."
        )
    if "incumbent_cost" not in assumptions or not re.fullmatch(r"[0-9]+", assumptions["incumbent_cost"]):
        raise PublishReceiptError(
            f"Receipt assumption incumbent_cost must be a non-negative integer, got {assumptions.get('incumbent_cost')!r}."
        )
    if "submission_id" in assumptions and assumptions["submission_id"] != sub_id:
        raise PublishReceiptError(
            f"Receipt assumption submission_id={assumptions['submission_id']!r} != {sub_id!r}."
        )
    authorship_mode = assumptions.get("authorship_mode", "")
    if authorship_mode not in _VALID_AUTHORSHIP_MODES:
        raise PublishReceiptError(
            f"Receipt assumption authorship_mode={authorship_mode!r} must be one of "
            f"{sorted(_VALID_AUTHORSHIP_MODES)}."
        )

    raw_case_id = assumptions.get("case_id", "").strip()
    case_id: str | None = raw_case_id or None
    race_cases = open_race.get("cases") or []
    valid_case_ids = {
        str(c["case_id"]) for c in race_cases if isinstance(c, Mapping) and c.get("case_id")
    }
    raw_case_baselines = open_race.get("case_baselines") or {}
    case_baselines: dict[str, int] = {
        str(k): int(v)
        for k, v in raw_case_baselines.items()
        if isinstance(v, int) and not isinstance(v, bool) and v > 0
    }
    raw_case_refs = open_race.get("case_reference_incumbents") or {}
    case_reference_costs: dict[str, int] = {
        str(k): int(v)
        for k, v in raw_case_refs.items()
        if isinstance(v, int) and not isinstance(v, bool) and v > 0
    }
    is_multi_case = len(race_cases) > 1
    if is_multi_case:
        if case_id is None:
            raise PublishReceiptError(
                f"Multi-case race ({rid}, v{spec_ver}) requires receipt assumption case_id."
            )
        if case_id not in case_baselines or (valid_case_ids and case_id not in valid_case_ids):
            raise PublishReceiptError(
                f"Unknown case_id {case_id!r} for race ({rid}, v{spec_ver})."
            )
        all_cases_present = False
        case_costs: dict[str, int] | None = {case_id: cost}
        case_baseline_cost: int | None = case_baselines[case_id]
    elif case_id is not None:
        if case_baselines and case_id not in case_baselines:
            raise PublishReceiptError(
                f"Unknown case_id {case_id!r} for race ({rid}, v{spec_ver})."
            )
        all_cases_present = False
        case_costs = {case_id: cost}
        case_baseline_cost = case_baselines.get(case_id)
    else:
        all_cases_present = True
        case_costs = None
        case_baseline_cost = None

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
    is_bound_submission = assumptions.get("sbean_kind") == "bound"
    event_id = f"evt-pr-{pr_num}-{head_sha[:12]}"
    entry_id = f"B-{rid}-v{spec_ver}-PR{pr_num}" if is_bound_submission else f"E-{rid}-v{spec_ver}-PR{pr_num}"
    for ev in existing:
        if ev.get("event_id") == event_id or ev.get("entry_id") == entry_id or (is_bound_submission and ev.get("bound_id") == entry_id):
            existing_merge = ev.get("merge_commit_sha")
            if (
                require_merge_commit
                and existing_merge
                and merge_sha is not None
                and str(existing_merge).lower() != merge_sha
            ):
                raise PublishReceiptError(
                    f"Conflicting merge_commit_sha for {entry_id}: "
                    f"ledger has {existing_merge!r}, got {merge_sha!r}."
                )
            return {
                "ok": True,
                "status": "duplicate_noop",
                "appended": False,
                "sbean_kind": "bound" if is_bound_submission else "alg",
                "event_id": str(ev.get("event_id") or event_id),
                "entry_id": str(ev.get("bound_id") or ev.get("entry_id") or entry_id),
                "discovery_id": str(ev.get("discovery_id") or expected_discovery_id),
                "race_id": rid,
                "spec_version": spec_ver,
                "case_id": ev.get("case_id"),
                "cost": int(ev.get("lower_bound", ev.get("work_cost", cost))),
                "merge_commit_sha": (
                    str(existing_merge).lower() if existing_merge else merge_sha
                ),
            }

    # Prevent duplicate credit by re-submitting an identical canonical .sbean across PRs.
    target_ev_type = "lower_bound_evaluated" if is_bound_submission else "plan_evaluated"
    for ev in existing:
        if ev.get("type") != target_ev_type:
            continue
        if (
            ev.get("race_id") == rid
            and ev.get("spec_version") == spec_ver
            and ev.get("case_id") == case_id
            and str(ev.get("canonical_sbean_sha256") or "").lower() == canonical_sbean_sha256
        ):
            raise PublishReceiptError(
                f"Duplicate canonical_sbean_sha256 {canonical_sbean_sha256[:12]}... "
                f"already recorded by {ev.get('bound_id') or ev.get('entry_id')} for ({rid}, v{spec_ver}, case={case_id})."
            )

    ts = str(recorded_at_utc or receipt.get("timestamp_utc") or _utc_now())
    if historical_recovery and existing:
        # Evaluate strict improvement chronologically against prior events at `ts` only,
        # never allowing historical recovery to displace a better current incumbent.
        prior_slice = [
            ev
            for ev in existing
            if ev.get("type") != "plan_evaluated" or str(ev.get("recorded_at") or "") <= ts
        ]
        prior_replay = replay_events(prior_slice, mode="production") if prior_slice else None
    else:
        prior_replay = replay_events(existing, mode="production") if existing else None
    parent_id: str | None = None
    baseline_cost = int(open_race["baseline_cost"])
    if case_id is not None and "case_baseline_cost" in assumptions:
        if assumptions["case_baseline_cost"] != str(case_baseline_cost):
            raise PublishReceiptError(
                f"Receipt assumption case_baseline_cost={assumptions['case_baseline_cost']!r} "
                f"!= expected {case_baseline_cost!r}."
            )
    if case_id is not None:
        if case_baseline_cost is None:
            raise PublishReceiptError(
                f"Missing case_baseline_cost for case_id {case_id!r} on ({rid}, v{spec_ver})."
            )
        incumbent_cost = case_baseline_cost
        ref_cost = case_reference_costs.get(case_id)
        if ref_cost is not None and ref_cost < incumbent_cost:
            incumbent_cost = ref_cost
        if prior_replay is not None:
            cinc = prior_replay.case_incumbents.get((rid, spec_ver, case_id))
            if cinc is not None and int(cinc["work_cost"]) < incumbent_cost:
                incumbent_cost = int(cinc["work_cost"])
                parent_id = str(cinc["entry_id"])
    else:
        incumbent_cost = baseline_cost
        if prior_replay is not None:
            inc = prior_replay.incumbents.get((rid, spec_ver))
            if inc is not None:
                incumbent_cost = int(inc["work_cost"])
                parent_id = str(inc["entry_id"])

    if is_bound_submission:
        if assumptions.get("proof_replayed") != "True":
            raise PublishReceiptError(
                "Lower-bound receipt lacks fresh Lean replay (proof_replayed must be 'True')."
            )
        admissible_space = assumptions.get("admissible_space", "")
        if admissible_space != "full_admissible_space":
            raise PublishReceiptError(
                f"Only full_admissible_space lower-bound receipts may enter the competitive ledger (got {admissible_space!r})."
            )
        proof_strategy = assumptions.get("proof_strategy", "")
        if proof_strategy not in VALID_BOUND_STRATEGIES:
            raise PublishReceiptError(f"Unsupported lower-bound proof_strategy: {proof_strategy!r}.")
        vlb_raw = assumptions.get("verified_lower_bound")
        if vlb_raw is None or not re.fullmatch(r"[0-9]+", vlb_raw) or int(vlb_raw) != cost:
            raise PublishReceiptError(
                f"Receipt verified_lower_bound ({vlb_raw!r}) must match receipt cost ({cost})."
            )
        if cost <= 0:
            raise PublishReceiptError("Trivial lower bound (0) does not earn competitive lower-bound progress.")
        if cost > incumbent_cost:
            raise PublishReceiptError(
                f"Integrity hold: lower bound {cost} exceeds current feasible incumbent {incumbent_cost}."
            )
        prev_lb_val = 0
        if prior_replay is not None:
            cur_lb = prior_replay.lower_bound_incumbents.get((rid, spec_ver, case_id))
            if cur_lb is not None:
                prev_lb_val = int(cur_lb["lower_bound"])
        if cost <= prev_lb_val:
            raise PublishReceiptError(
                f"No strict lower-bound improvement: {cost} <= current proved lower bound {prev_lb_val}."
            )

        new_events = list(existing)
        has_race_reg = any(
            ev.get("type") == "race_registered"
            and ev.get("race_id") == rid
            and ev.get("spec_version") == spec_ver
            for ev in existing
        )
        if not has_race_reg:
            race_ev_b: dict[str, Any] = {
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
                "metadata": {"licence_hold_gm": False, "source": "clean_room_apache2"},
            }
            if case_baselines:
                race_ev_b["case_baselines"] = dict(sorted(case_baselines.items()))
            if case_reference_costs:
                race_ev_b["case_reference_costs"] = dict(sorted(case_reference_costs.items()))
            new_events.append(race_ev_b)

        agent_id, agent_name, resolved_slot = _resolve_agent_slot_and_num_for_receipt(
            existing,
            owner_id=eff_owner_id,
            owner_handle=eff_handle,
            authorship_mode=authorship_mode,
            ts=ts,
            requested_slot=requested_slot,
            request_new_slot=request_new_slot,
            preferred_agent_name=preferred_agent_name,
            machine_label=machine_label,
            device_fingerprint_sha256=device_fingerprint_sha256,
            identity_registry_path=identity_registry_path,
        )
        closes_case = cost == incumbent_cost
        bound_ev: dict[str, Any] = {
            "schema_version": EVENT_SCHEMA_VERSION,
            "event_id": event_id,
            "type": "lower_bound_evaluated",
            "bound_id": entry_id,
            "race_id": rid,
            "spec_version": spec_ver,
            "owner_id": eff_owner_id,
            "owner_handle": eff_handle,
            "agent_id": agent_id,
            "agent_name": agent_name,
            "slot": resolved_slot,
            "authorship_mode": authorship_mode,
            "lower_bound": cost,
            "strategy": proof_strategy,
            "proof_verified": True,
            "full_admissible_space": True,
            "close_on_optimal": closes_case,
            "source_kind": "sbean",
            "source_sha256": str(receipt["source_sha256"]),
            "canonical_sbean_sha256": canonical_sbean_sha256,
            "verifier_repo_id": int(_EXPECTED_VERIFIER_REPO_ID),
            "verifier_commit_sha": verifier_commit_sha,
            "submission_id": sub_id,
            "pr_number": pr_num,
            "pr_head_sha": head_sha,
            "discovery_id": expected_discovery_id,
            "theorem": theorem,
            "lean_version": str(receipt.get("lean_version") or "4.14.0"),
            "axioms": sorted(set(axioms)),
            "receipt_signature_algorithm": ALG_HYBRID,
            "is_fixture": False,
            "recorded_at": ts,
        }
        if case_id is not None:
            bound_ev["case_id"] = case_id
        if merge_sha is not None:
            bound_ev["merge_commit_sha"] = merge_sha
        new_events.append(bound_ev)

        new_replay = replay_events(new_events, mode="production")
        assert_replay_invariants(new_replay)
        write_events_jsonl(ledger_path, new_events)

        retirement_plan = None
        if closes_case and case_id is not None:
            retirement_plan = plan_atomic_retirement(
                race_id=rid,
                spec_version=spec_ver,
                case_id=case_id,
                upper_cost=incumbent_cost,
                lower_cost=cost,
                theorem=theorem,
                axioms=sorted(set(axioms)),
                proof_scope="full_admissible_space",
                lean_exit_code=0,
                contract_sha256=str(receipt["spec_sha256"]),
                historical_entry_ids=[parent_id] if parent_id else [],
            )

        return {
            "ok": True,
            "status": "appended",
            "appended": True,
            "sbean_kind": "bound",
            "submission_outcome": "optimality_certification" if closes_case else "lower_bound_discovery",
            "event_id": event_id,
            "entry_id": entry_id,
            "bound_id": entry_id,
            "discovery_id": expected_discovery_id,
            "race_id": rid,
            "spec_version": spec_ver,
            "case_id": case_id,
            "verified_lower_bound": cost,
            "previous_lower_bound": prev_lb_val,
            "incumbent_upper_bound": incumbent_cost,
            "closes_case_optimal": closes_case,
            "retirement_plan": retirement_plan,
            "authorship_mode": authorship_mode,
            "merge_commit_sha": merge_sha,
            "owner_id": eff_owner_id,
            "owner_handle": eff_handle,
            "signature_algorithm": ALG_HYBRID,
        }

    if cost >= incumbent_cost:
        raise PublishReceiptError(
            f"No strict improvement: receipt cost {cost} is not < incumbent {incumbent_cost}"
            + (f" at historical timestamp {ts}." if historical_recovery else ".")
        )

    new_events = list(existing)

    has_race_reg = any(
        ev.get("type") == "race_registered"
        and ev.get("race_id") == rid
        and ev.get("spec_version") == spec_ver
        for ev in existing
    )
    if not has_race_reg:
        race_ev: dict[str, Any] = {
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
        if case_baselines:
            race_ev["case_baselines"] = dict(sorted(case_baselines.items()))
        if case_reference_costs:
            race_ev["case_reference_costs"] = dict(sorted(case_reference_costs.items()))
        new_events.append(race_ev)

    agent_id, agent_name, resolved_slot = _resolve_agent_slot_and_num_for_receipt(
        existing,
        owner_id=eff_owner_id,
        owner_handle=eff_handle,
        authorship_mode=authorship_mode,
        ts=ts,
        requested_slot=requested_slot,
        request_new_slot=request_new_slot,
        preferred_agent_name=preferred_agent_name,
        machine_label=machine_label,
        device_fingerprint_sha256=device_fingerprint_sha256,
        identity_registry_path=identity_registry_path,
    )
    plan_digest = str(receipt.get("canonical_plan_sha256") or receipt["source_sha256"])
    plan_ev: dict[str, Any] = {
        "schema_version": EVENT_SCHEMA_VERSION,
        "event_id": event_id,
        "type": "plan_evaluated",
        "entry_id": entry_id,
        "race_id": rid,
        "spec_version": spec_ver,
        "parent_id": parent_id,
        "owner_id": eff_owner_id,
        "owner_handle": eff_handle,
        "agent_id": agent_id,
        "agent_name": agent_name,
        "slot": resolved_slot,
        "authorship_mode": authorship_mode,
        "work_cost": cost,
        "metric_unit": str(open_race["work_unit"]),
        "plan_digest": plan_digest,
        "source_kind": "sbean",
        "source_sha256": str(receipt["source_sha256"]),
        "canonical_sbean_sha256": canonical_sbean_sha256,
        "lowered_ir_sha256": lowered_ir_sha256,
        "verifier_repo_id": int(_EXPECTED_VERIFIER_REPO_ID),
        "verifier_commit_sha": verifier_commit_sha,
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
        "all_cases_present": all_cases_present,
        "zero_threshold_valid": True,
        "receipt_signature_algorithm": ALG_HYBRID,
        "is_fixture": False,
        "recorded_at": ts,
    }
    if case_id is not None:
        plan_ev["case_id"] = case_id
        plan_ev["case_baseline_cost"] = case_baseline_cost
        plan_ev["case_costs"] = case_costs
    if merge_sha is not None:
        plan_ev["merge_commit_sha"] = merge_sha
    new_events.append(plan_ev)

    # Verify full replay and scoring invariants before persisting!
    new_replay = replay_events(new_events, mode="production")
    assert_replay_invariants(new_replay)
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
        "case_id": case_id,
        "cost": cost,
        "case_baseline_cost": case_baseline_cost,
        "incumbent_before": incumbent_cost,
        "all_cases_present": all_cases_present,
        "authorship_mode": authorship_mode,
        "parent_id": parent_id,
        "merge_commit_sha": merge_sha,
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
    parser.add_argument("--merge-commit-sha", default=None)
    parser.add_argument("--require-merge-commit", action="store_true")
    parser.add_argument("--historical-recovery", action="store_true")
    parser.add_argument("--recorded-at-utc", default=None)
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
        merge_commit_sha=args.merge_commit_sha,
        require_merge_commit=bool(args.require_merge_commit),
        owner_id=args.owner_id,
        owner_handle=args.owner_handle,
        keyring_path=args.keyring,
        ledger_path=args.ledger,
        snapshot_path=args.snapshot,
        recorded_at_utc=args.recorded_at_utc,
        historical_recovery=bool(args.historical_recovery),
    )
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
