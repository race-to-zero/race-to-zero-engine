# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Provenance tracing, transitive impact analysis, and cascading re-verification.

Pure Python 3.12+ stdlib (zero external dependencies).

Design rules:
- Every accepted discovery is traced across all 10 provenance links; missing
  links are explicitly flagged `missing: true` and NEVER silently fabricated.
- Dependency traversal uses BFS with a visited set so cyclic graphs terminate
  safely.
- Correction cascades are strictly append-only (NEVER mutate or delete prior
  events).
- Items flagged by `reverification_required` stay suspended (and excluded from
  the active leaderboard) until a subsequent `reverified` event referencing the
  exact `correction_id` with `reverified_passed: true` clears them. Revocations
  are terminal.
"""

from __future__ import annotations

from collections import deque
from datetime import datetime, timezone
import hashlib
import json
from typing import Any, Sequence

from .log import ZERO_HASH, compute_event_sha256

PROVENANCE_LINKS: tuple[str, ...] = (
    "original_submission",
    "contributor",
    "parent_discovery",
    "mathematical_specification",
    "verification_evidence",
    "compiler_version",
    "dependency_revisions",
    "benchmark_evidence",
    "review_decisions",
    "publication_event",
)


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sha256_obj(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _link(value: Any, *, present: bool, extra: dict[str, Any] | None = None) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "present": bool(present),
        "missing": not bool(present),
        "value": value if present else None,
    }
    if extra:
        entry.update(extra)
    return entry


def _extract_payload(event: dict[str, Any]) -> dict[str, Any]:
    p = event.get("payload")
    return p if isinstance(p, dict) else {}


def _extract_record(event: dict[str, Any]) -> dict[str, Any]:
    payload = _extract_payload(event)
    rec = payload.get("record")
    if isinstance(rec, dict):
        return rec
    return payload


def _extract_key_ids(event: dict[str, Any]) -> set[str]:
    rec = _extract_record(event)
    payload = _extract_payload(event)
    keys: set[str] = set()
    for src in (payload, rec):
        for field in ("key_id", "verifier_key_id", "operator_key_id", "checkpoint_key_id", "signing_key_id"):
            val = src.get(field)
            if isinstance(val, str) and val:
                keys.add(val)
        multi = src.get("key_ids")
        if isinstance(multi, list):
            for item in multi:
                if isinstance(item, str) and item:
                    keys.add(item)
        proof = src.get("proof")
        if isinstance(proof, dict):
            vk = proof.get("verifier_key_id")
            if isinstance(vk, str) and vk:
                keys.add(vk)
            vks = proof.get("key_ids")
            if isinstance(vks, list):
                keys.update(k for k in vks if isinstance(k, str) and k)
        benches = src.get("benchmarks")
        if isinstance(benches, list):
            for b in benches:
                if isinstance(b, dict):
                    bk = b.get("operator_key_id") or b.get("key_id")
                    if isinstance(bk, str) and bk:
                        keys.add(bk)
    return keys


def _extract_operator_ids(event: dict[str, Any]) -> set[str]:
    rec = _extract_record(event)
    payload = _extract_payload(event)
    ops: set[str] = set()
    for src in (payload, rec):
        val = src.get("operator_id")
        if isinstance(val, str) and val:
            ops.add(val)
        benches = src.get("benchmarks")
        if isinstance(benches, list):
            for b in benches:
                if isinstance(b, dict):
                    op = b.get("operator_id")
                    if isinstance(op, str) and op:
                        ops.add(op)
    return ops


def _extract_compiler_versions(event: dict[str, Any]) -> set[str]:
    rec = _extract_record(event)
    payload = _extract_payload(event)
    versions: set[str] = set()
    for src in (payload, rec):
        for field in ("compiler_version", "lean_version", "bean_version", "toolchain_version"):
            val = src.get(field)
            if isinstance(val, str) and val:
                versions.add(val)
        proof = src.get("proof")
        if isinstance(proof, dict):
            for field in ("compiler_version", "lean_version", "bean_version"):
                val = proof.get(field)
                if isinstance(val, str) and val:
                    versions.add(val)
        deps = src.get("dependency_revisions")
        if isinstance(deps, dict):
            for val in deps.values():
                if isinstance(val, str) and val:
                    versions.add(val)
    return versions


def _extract_spec_ids(event: dict[str, Any]) -> set[str]:
    rec = _extract_record(event)
    payload = _extract_payload(event)
    specs: set[str] = set()
    for src in (payload, rec):
        spec = src.get("spec")
        if isinstance(spec, dict):
            rid = spec.get("race_id")
            sv = spec.get("spec_version")
            sha = spec.get("spec_sha256")
            if isinstance(sha, str) and sha:
                specs.add(sha)
            if isinstance(rid, str) and rid:
                specs.add(rid)
                if isinstance(sv, int):
                    specs.add(f"{rid}:v{sv}")
        for field in ("spec_id", "spec_sha256"):
            val = src.get(field)
            if isinstance(val, str) and val:
                specs.add(val)
        rid = src.get("race_id")
        sv = src.get("spec_version")
        if isinstance(rid, str) and rid:
            specs.add(rid)
            if isinstance(sv, int):
                specs.add(f"{rid}:v{sv}")
    return specs


def _extract_parent_id(event: dict[str, Any]) -> str | None:
    rec = _extract_record(event)
    payload = _extract_payload(event)
    for src in (rec, payload):
        parent = src.get("parent")
        if isinstance(parent, dict):
            pid = parent.get("parent_discovery_id")
            if isinstance(pid, str) and pid and pid != "none":
                return pid
        pid = src.get("parent_discovery_id")
        if isinstance(pid, str) and pid and pid != "none":
            return pid
    return None


def _is_discovery_event(event: dict[str, Any]) -> bool:
    return event.get("event_type") == "discovery" and isinstance(event.get("discovery_id"), str)


def trace_discovery_lineage(
    events: Sequence[dict[str, Any]],
    discovery_id: str,
) -> dict[str, Any]:
    """Trace a discovery across all 10 provenance links, flagging missing links explicitly."""
    disc_events_by_id: dict[str, dict[str, Any]] = {}
    for ev in events:
        if _is_discovery_event(ev):
            disc_events_by_id.setdefault(ev["discovery_id"], ev)

    target_ev = disc_events_by_id.get(discovery_id)
    if target_ev is None:
        return {
            "discovery_id": discovery_id,
            "found": False,
            "complete": False,
            "missing_links": list(PROVENANCE_LINKS),
            "links": {k: _link(None, present=False) for k in PROVENANCE_LINKS},
        }

    rec = _extract_record(target_ev)
    payload = _extract_payload(target_ev)

    # 1. original_submission
    source = rec.get("source") if isinstance(rec.get("source"), dict) else payload.get("source")
    if isinstance(source, dict) and source.get("source_sha256"):
        orig_sub = _link(source, present=True)
    elif payload.get("source_sha256"):
        orig_sub = _link({"source_sha256": payload["source_sha256"], "source_ref": payload.get("source_ref")}, present=True)
    else:
        orig_sub = _link(None, present=False)

    # 2. contributor
    contrib = rec.get("contributor") if isinstance(rec.get("contributor"), dict) else payload.get("contributor")
    if isinstance(contrib, dict) and contrib.get("owner_id"):
        contrib_link = _link(contrib, present=True)
    else:
        contrib_link = _link(None, present=False)

    # 3. parent_discovery
    parent_info = rec.get("parent") if isinstance(rec.get("parent"), dict) else None
    parent_id = _extract_parent_id(target_ev)
    if parent_id is None:
        parent_link = _link(
            {"parent_discovery_id": None, "parent_content_sha256": None},
            present=True,
            extra={"is_root": True},
        )
    else:
        parent_exists = parent_id in disc_events_by_id
        parent_sha = (
            parent_info.get("parent_content_sha256")
            if parent_info is not None
            else payload.get("parent_content_sha256")
        )
        parent_link = _link(
            {"parent_discovery_id": parent_id, "parent_content_sha256": parent_sha},
            present=parent_exists,
            extra={"is_root": False, "parent_present_in_log": parent_exists},
        )

    # 4. mathematical_specification
    spec = rec.get("spec") if isinstance(rec.get("spec"), dict) else payload.get("spec")
    if isinstance(spec, dict) and spec.get("race_id") and spec.get("spec_sha256"):
        spec_link = _link(spec, present=True)
    else:
        spec_link = _link(None, present=False)

    # 5. verification_evidence
    proof = rec.get("proof") if isinstance(rec.get("proof"), dict) else payload.get("proof")
    if isinstance(proof, dict) and proof.get("receipt_sha256"):
        ver_link = _link(proof, present=True)
    else:
        ver_link = _link(None, present=False)

    # 6. compiler_version
    comp_versions = sorted(_extract_compiler_versions(target_ev))
    comp_link = _link(comp_versions, present=len(comp_versions) > 0)

    # 7. dependency_revisions
    deps = rec.get("dependency_revisions")
    if deps is None:
        deps = payload.get("dependency_revisions")
    if isinstance(deps, dict) and len(deps) > 0:
        deps_link = _link(deps, present=True)
    elif isinstance(deps, list) and len(deps) > 0:
        deps_link = _link(deps, present=True)
    else:
        deps_link = _link(None, present=False)

    # 8. benchmark_evidence
    benches = rec.get("benchmarks")
    if benches is None:
        benches = payload.get("benchmarks")
    if isinstance(benches, list) and len(benches) > 0:
        bench_link = _link(benches, present=True)
    else:
        bench_link = _link(None, present=False)

    # 9. review_decisions
    reviews = rec.get("review_decisions")
    if reviews is None:
        reviews = payload.get("review_decisions")
    if isinstance(reviews, list) and len(reviews) > 0:
        review_link = _link(reviews, present=True)
    else:
        review_link = _link(None, present=False)

    # 10. publication_event
    has_pub = bool(target_ev.get("event_sha256") and target_ev.get("seq") is not None)
    pub_link = _link(
        {
            "seq": target_ev.get("seq"),
            "event_sha256": target_ev.get("event_sha256"),
            "content_sha256": target_ev.get("content_sha256"),
            "timestamp_utc": target_ev.get("timestamp_utc"),
        },
        present=has_pub,
    )

    links = {
        "original_submission": orig_sub,
        "contributor": contrib_link,
        "parent_discovery": parent_link,
        "mathematical_specification": spec_link,
        "verification_evidence": ver_link,
        "compiler_version": comp_link,
        "dependency_revisions": deps_link,
        "benchmark_evidence": bench_link,
        "review_decisions": review_link,
        "publication_event": pub_link,
    }
    missing = [k for k in PROVENANCE_LINKS if links[k]["missing"]]
    return {
        "discovery_id": discovery_id,
        "found": True,
        "complete": len(missing) == 0,
        "missing_links": missing,
        "links": links,
    }


def find_dependent_discoveries(
    events: Sequence[dict[str, Any]],
    *,
    affected_discovery_id: str | None = None,
    affected_spec_id: str | None = None,
    affected_compiler_version: str | None = None,
    affected_operator_id: str | None = None,
    affected_key_id: str | None = None,
) -> list[str]:
    """BFS traversal finding every discovery transitively depending on compromised artifacts.

    Safely handles cyclic parent references without infinite loops.
    """
    children: dict[str, list[str]] = {}
    seeds: set[str] = set()
    known_ids: set[str] = set()

    for ev in events:
        if not _is_discovery_event(ev):
            continue
        did = ev["discovery_id"]
        known_ids.add(did)
        pid = _extract_parent_id(ev)
        if pid is not None:
            children.setdefault(pid, []).append(did)

        if affected_discovery_id is not None and did == affected_discovery_id:
            seeds.add(did)
        if affected_spec_id is not None and affected_spec_id in _extract_spec_ids(ev):
            seeds.add(did)
        if affected_compiler_version is not None and affected_compiler_version in _extract_compiler_versions(ev):
            seeds.add(did)
        if affected_operator_id is not None and affected_operator_id in _extract_operator_ids(ev):
            seeds.add(did)
        if affected_key_id is not None and affected_key_id in _extract_key_ids(ev):
            seeds.add(did)

    # Also follow descendants even if caller passed an affected_discovery_id referenced as parent.
    if affected_discovery_id is not None:
        seeds.add(affected_discovery_id)

    visited: set[str] = set()
    queue: deque[str] = deque(sorted(seeds))
    while queue:
        cur = queue.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        for child in sorted(children.get(cur, ())):
            if child not in visited:
                queue.append(child)

    # Include only discoveries present in the event log (keeps output strictly factual).
    return sorted(did for did in visited if did in known_ids)


def emit_correction_cascade(
    events: Sequence[dict[str, Any]],
    *,
    reason: str,
    trigger_kind: str,
    actor_id: str,
    affected_discovery_id: str | None = None,
    affected_spec_id: str | None = None,
    affected_compiler_version: str | None = None,
    affected_operator_id: str | None = None,
    affected_key_id: str | None = None,
    timestamp_utc: str | None = None,
) -> list[dict[str, Any]]:
    """Generate append-only linked `correction` + `reverification_required` events.

    NEVER mutates or erases prior events in `events`.
    """
    if not any((
        affected_discovery_id,
        affected_spec_id,
        affected_compiler_version,
        affected_operator_id,
        affected_key_id,
    )):
        raise ValueError("At least one affected_* selector must be provided.")
    if not reason or not trigger_kind or not actor_id:
        raise ValueError("reason, trigger_kind, and actor_id must be non-empty strings.")

    ts = timestamp_utc or _utc_now()
    affected = find_dependent_discoveries(
        events,
        affected_discovery_id=affected_discovery_id,
        affected_spec_id=affected_spec_id,
        affected_compiler_version=affected_compiler_version,
        affected_operator_id=affected_operator_id,
        affected_key_id=affected_key_id,
    )

    next_seq = max((int(ev.get("seq", 0)) for ev in events), default=0) + 1
    prev_hash = (
        str(events[-1]["event_sha256"])
        if events and isinstance(events[-1].get("event_sha256"), str)
        else ZERO_HASH
    )

    # Deterministic correction ID derived from trigger + affected set + seq.
    corr_num = next_seq
    correction_id = f"RTZ-CORR-{corr_num:06d}"

    def _make_event(discovery_id: str, event_type: str, payload: dict[str, Any]) -> dict[str, Any]:
        nonlocal next_seq, prev_hash
        content_sha = _sha256_obj({
            "discovery_id": discovery_id,
            "event_type": event_type,
            "payload": payload,
            "timestamp_utc": ts,
        })
        body: dict[str, Any] = {
            "seq": next_seq,
            "prev_event_sha256": prev_hash,
            "discovery_id": discovery_id,
            "event_type": event_type,
            "content_sha256": content_sha,
            "timestamp_utc": ts,
            "payload": payload,
        }
        body["event_sha256"] = compute_event_sha256(body)
        next_seq += 1
        prev_hash = body["event_sha256"]
        return body

    emitted: list[dict[str, Any]] = []
    corr_payload = {
        "correction_id": correction_id,
        "trigger_kind": trigger_kind,
        "actor_id": actor_id,
        "reason": reason,
        "corrects_discovery_id": affected_discovery_id,
        "affected_spec_id": affected_spec_id,
        "affected_compiler_version": affected_compiler_version,
        "affected_operator_id": affected_operator_id,
        "affected_key_id": affected_key_id,
        "affected_discovery_ids": affected,
    }
    emitted.append(_make_event(f"RTZ-{corr_num:06d}", "correction", corr_payload))

    for target_id in affected:
        rev_payload = {
            "correction_id": correction_id,
            "target_discovery_id": target_id,
            "trigger_kind": trigger_kind,
            "actor_id": actor_id,
            "reason": reason,
        }
        emitted.append(_make_event(target_id, "reverification_required", rev_payload))

    return emitted


def reconstruct_clean_state_after_recovery(
    events: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    """Deterministically rebuild active/suspended/revoked state and leaderboard.

    Items flagged by `reverification_required` remain suspended until a later
    `reverified` event references the exact `correction_id` with
    `reverified_passed=True`. Revocations are terminal.
    """
    ordered = sorted(events, key=lambda e: int(e.get("seq", 0)))

    discoveries: dict[str, dict[str, Any]] = {}
    pending_corrections: dict[str, set[str]] = {}
    suspension_reasons: dict[str, list[str]] = {}
    revoked_ids: set[str] = set()
    revocation_reasons: dict[str, str] = {}
    correction_log: list[dict[str, Any]] = []
    reverified_log: list[dict[str, Any]] = []

    for ev in ordered:
        et = ev.get("event_type")
        payload = _extract_payload(ev)

        if et == "discovery":
            did = str(ev["discovery_id"])
            rec = _extract_record(ev)
            spec = rec.get("spec") if isinstance(rec.get("spec"), dict) else {}
            proof = rec.get("proof") if isinstance(rec.get("proof"), dict) else {}
            discoveries[did] = {
                "discovery_id": did,
                "seq": int(ev.get("seq", 0)),
                "race_id": spec.get("race_id") or payload.get("race_id"),
                "spec_version": spec.get("spec_version") or payload.get("spec_version") or 1,
                "cost": proof.get("cost") if proof.get("cost") is not None else payload.get("cost"),
                "content_sha256": ev.get("content_sha256"),
                "event_sha256": ev.get("event_sha256"),
            }
            pending_corrections.setdefault(did, set())
            suspension_reasons.setdefault(did, [])

        elif et == "correction":
            correction_log.append({
                "correction_id": payload.get("correction_id"),
                "trigger_kind": payload.get("trigger_kind"),
                "reason": payload.get("reason"),
                "affected_discovery_ids": list(payload.get("affected_discovery_ids", [])),
                "seq": int(ev.get("seq", 0)),
            })

        elif et == "reverification_required":
            target = payload.get("target_discovery_id") or ev.get("discovery_id")
            corr_id = payload.get("correction_id")
            if isinstance(target, str) and isinstance(corr_id, str):
                pending_corrections.setdefault(target, set()).add(corr_id)
                reason = payload.get("reason")
                if isinstance(reason, str) and reason:
                    suspension_reasons.setdefault(target, []).append(f"{corr_id}: {reason}")

        elif et == "revocation":
            target = payload.get("revokes_discovery_id") or ev.get("discovery_id")
            if isinstance(target, str):
                revoked_ids.add(target)
                revocation_reasons[target] = str(payload.get("reason", "revoked"))

        elif et == "reverified":
            target = payload.get("target_discovery_id") or ev.get("discovery_id")
            corr_id = payload.get("correction_id")
            passed = bool(payload.get("reverified_passed", False))
            if isinstance(target, str) and isinstance(corr_id, str) and passed:
                if target not in revoked_ids:
                    pending_corrections.get(target, set()).discard(corr_id)
                reverified_log.append({
                    "target_discovery_id": target,
                    "correction_id": corr_id,
                    "seq": int(ev.get("seq", 0)),
                    "reverified_passed": True,
                })

    active: list[str] = []
    suspended: list[str] = []
    revoked: list[str] = []
    reverification_queue: list[dict[str, Any]] = []
    leaderboard: dict[str, dict[str, Any]] = {}

    for did in sorted(discoveries.keys(), key=lambda k: (discoveries[k]["seq"], k)):
        item = discoveries[did]
        if did in revoked_ids:
            revoked.append(did)
            continue
        pending = sorted(pending_corrections.get(did, set()))
        if pending:
            suspended.append(did)
            reverification_queue.append({
                "discovery_id": did,
                "pending_correction_ids": pending,
                "reasons": list(suspension_reasons.get(did, [])),
            })
            continue

        active.append(did)
        race_id = item.get("race_id")
        spec_version = item.get("spec_version")
        cost = item.get("cost")
        if race_id and type(cost) is int and cost >= 0:
            key = f"{race_id}:v{spec_version}"
            cur = leaderboard.get(key)
            # Strict reduction only; ties preserve the earlier event (ordered by seq).
            if cur is None or cost < cur["cost"]:
                leaderboard[key] = {
                    "race_id": race_id,
                    "spec_version": spec_version,
                    "discovery_id": did,
                    "cost": cost,
                    "seq": item["seq"],
                }

    return {
        "total_events_processed": len(ordered),
        "active_discoveries": active,
        "suspended_discoveries": suspended,
        "revoked_discoveries": revoked,
        "reverification_queue": reverification_queue,
        "active_leaderboard": leaderboard,
        "corrections": correction_log,
        "reverified_events": reverified_log,
        "revocation_reasons": revocation_reasons,
    }
