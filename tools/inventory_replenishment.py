#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Continuous inventory & replenishment assessment from authoritative data.

Computes honest saturation, headroom, lifecycle maturity, reserve, and runway
metrics from ``challenges/open_races.json``, ``challenges/headroom_report.json``,
an optional ledger JSONL (e.g. from ``origin/competition-data:events/ledger.jsonl``),
and an optional production ``snapshot.json`` for ``task_index`` reconciliation.

Invariants:
- Never counts ``portfolio_ready`` or ``planned_gen3`` as ``release_ready``.
- Separates family counts strictly by lifecycle maturity:
  ``proposed``, ``specified``, ``implemented``, ``independently_verified``,
  ``release_ready``, ``production_active``.
- Matches ledger events strictly by the 3-tuple ``(race_id, spec_version, case_id)``.
- Preserves valid ``cost == 0`` verified records in ``verified_with_record`` /
  incumbent tracking while excluding ``incumbent == 0`` cases (where strict
  improvement is impossible) from ``fresh_ml_cases`` and
  ``effective_remaining_cases``.
- Requires authoritative verification & publication evidence
  (``proof_verified is True``, non-empty ``merge_commit_sha`` or
  ``receipt_signature_algorithm`` or positive ``pr_number``) and excludes
  revoked events (``record_revoked``, ``submission_revoked``, ``revoked``,
  and standard withdrawal/reversal events).
- Excludes aliases, superseded versions, and revoked records from active counts.
- Preserves unknown telemetry as ``None`` (serialized as ``null``), never ``0``.

Usage:
    python3 -m tools.inventory_replenishment
    python3 -m tools.inventory_replenishment --ledger-git-ref origin/competition-data
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
from typing import Any, Mapping

REPO_ROOT = Path(__file__).resolve().parent.parent
CHALLENGES_DIR = REPO_ROOT / "challenges"
OPEN_RACES_PATH = CHALLENGES_DIR / "open_races.json"
HEADROOM_PATH = CHALLENGES_DIR / "headroom_report.json"
GEN2_BACKLOG_PATH = CHALLENGES_DIR / "ml_frontier_gen2_backlog.json"
GEN3_PORTFOLIO_PATH = CHALLENGES_DIR / "ml_frontier_gen3_portfolio.json"
DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
SATURATION_CLASSIFICATION_PATH = CHALLENGES_DIR / "saturation_classification.json"

MIN_ROLLING_RESERVE_CASES = 100
MAX_ROLLING_RESERVE_CASES = 500
MIN_FRONTIER_RESERVE_CASES = 30
TARGET_RUNWAY_MIN_DAYS = 7.0
TARGET_RUNWAY_MAX_DAYS = 14.0
RESERVE_VELOCITY_SLOPE = 7.0

LIFECYCLE_STAGES: tuple[str, ...] = (
    "proposed",
    "specified",
    "implemented",
    "proof_verified",
    "independently_verified",
    "release_authorised",
    "release_ready",
    "production_active",
)
_LIFECYCLE_RANK: dict[str, int] = {stage: idx for idx, stage in enumerate(LIFECYCLE_STAGES)}

REVOCATION_EVENT_TYPES: frozenset[str] = frozenset({
    "record_revoked",
    "submission_revoked",
    "revoked",
    "entry_withdrawn",
    "entry_suspended",
    "entry_reversed",
    "entry_rejected",
})

DEFAULT_TRIGGERS = {
    "min_fresh_ml_cases": 50,
    "min_reserve_families": 15,
    "min_frontier_reserve_cases": MIN_FRONTIER_RESERVE_CASES,
    "min_runway_days": 7.0,
    "marginal_repeat_share_warn": 0.5,
}


def _parse_iso(ts: str | None) -> datetime | None:
    if not ts or not isinstance(ts, str):
        return None
    s = ts.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def _parse_spec_version(raw: Any) -> int | None:
    if isinstance(raw, bool) or raw is None:
        return None
    if isinstance(raw, int):
        return raw if raw >= 1 else None
    if isinstance(raw, str):
        s = raw.strip().lstrip("vV")
        if s.isdigit():
            val = int(s)
            return val if val >= 1 else None
    return None


def _parse_non_negative_int(raw: Any) -> int | None:
    if isinstance(raw, bool) or raw is None:
        return None
    if isinstance(raw, int):
        return raw if raw >= 0 else None
    return None


def _is_alias_entry(obj: Mapping[str, Any]) -> bool:
    if obj.get("is_alias") is True:
        return True
    alias_of = obj.get("alias_of")
    if isinstance(alias_of, str) and alias_of.strip():
        return True
    if str(obj.get("status") or "").strip().lower() == "alias":
        return True
    if str(obj.get("lifecycle_state") or "").strip().lower() == "alias":
        return True
    return False


def _has_publication_evidence(event: Mapping[str, Any]) -> bool:
    merge_sha = event.get("merge_commit_sha")
    if isinstance(merge_sha, str) and merge_sha.strip():
        return True
    sig_alg = event.get("receipt_signature_algorithm")
    if isinstance(sig_alg, str) and sig_alg.strip():
        return True
    pr_no = event.get("pr_number")
    if isinstance(pr_no, int) and not isinstance(pr_no, bool) and pr_no > 0:
        return True
    return False


def _collect_revoked_refs(ledger_events: list[dict[str, Any]]) -> tuple[set[str], set[str]]:
    revoked_event_ids: set[str] = set()
    revoked_entry_ids: set[str] = set()
    for e in ledger_events:
        if not isinstance(e, Mapping):
            continue
        ev_type = str(e.get("type") or "").strip()
        if ev_type not in REVOCATION_EVENT_TYPES:
            continue
        for k in ("revoked_event_id", "target_event_id"):
            val = e.get(k)
            if isinstance(val, str) and val.strip():
                revoked_event_ids.add(val.strip())
        if ev_type in ("entry_withdrawn", "entry_suspended", "entry_reversed", "entry_rejected"):
            for k in ("entry_id", "target_entry_id"):
                val = e.get(k)
                if isinstance(val, str) and val.strip():
                    revoked_entry_ids.add(val.strip())
    return revoked_event_ids, revoked_entry_ids


def _evidence_record_maturity(ev_doc: Mapping[str, Any]) -> str | None:
    """Classify an ``evidence_record.json`` strictly from verified evidence fields.

    NEVER promotes a package to ``release_ready`` from proof replay + negative
    fixture rejection alone; requires independent readiness review AND explicit
    release authorisation.
    """
    if _is_alias_entry(ev_doc):
        return None
    rc = ev_doc.get("recorded_checks") if isinstance(ev_doc.get("recorded_checks"), Mapping) else {}
    lv = ev_doc.get("lean_verification") if isinstance(ev_doc.get("lean_verification"), Mapping) else {}
    proof_ok = (ev_doc.get("proof_replayed_ok") is True) or (rc.get("proof_replayed_ok") is True)
    neg_ok = (ev_doc.get("negative_fixture_rejected") is True) or (lv.get("negative_fixture_rejected") is True)
    indep_ok = (
        (ev_doc.get("independent_readiness_reviewed") is True)
        or (rc.get("independent_readiness_reviewed") is True)
    )
    release_auth = (
        (ev_doc.get("release_authorised") is True)
        or (rc.get("release_authorised") is True)
        or (ev_doc.get("release_authorized") is True)
        or (rc.get("release_authorized") is True)
    )
    if proof_ok and neg_ok and indep_ok and release_auth:
        return "release_ready"
    if proof_ok and indep_ok and release_auth:
        return "release_authorised"
    if proof_ok and indep_ok:
        return "independently_verified"
    if proof_ok and neg_ok:
        return "proof_verified"
    if proof_ok:
        return "implemented"
    return "specified"


def _classify_backlog_status(status: str, *, has_package_dir: bool = False) -> str | None:
    """Map backlog/portfolio status strings strictly to lifecycle maturity.

    NEVER maps ``portfolio_ready`` or ``planned_gen3`` to ``release_ready``.
    """
    st = status.strip()
    if not st:
        return None
    if st in ("open", "production_active", "active_open") or st.startswith("open_gen"):
        return "production_active"
    if st == "release_ready":
        return "release_ready"
    if st == "independently_verified":
        return "independently_verified"
    if st == "implemented":
        return "implemented"
    if st in ("ready_gen2_wave", "staged"):
        return "implemented" if has_package_dir else "specified"
    if st in ("portfolio_ready", "specified", "ready_release", "proposed_ready"):
        return "specified"
    if st in (
        "planned_gen3",
        "proposed",
        "verifier_blocked",
        "verifier_extension_needed",
        "needs_verifier_extension",
        "staged_design",
        "queued_difficulty_audit",
    ):
        return "proposed"
    return "proposed"


def _promote_family_stage(family_stages: dict[str, str], family_id: str, stage: str) -> None:
    if not family_id or stage not in _LIFECYCLE_RANK:
        return
    prev = family_stages.get(family_id)
    if prev is None or _LIFECYCLE_RANK[stage] > _LIFECYCLE_RANK[prev]:
        family_stages[family_id] = stage


def compute_family_lifecycle(
    open_doc: Mapping[str, Any],
    *,
    challenges_dir: Path | None = None,
    gen2_backlog_doc: Mapping[str, Any] | None = None,
    gen3_portfolio_doc: Mapping[str, Any] | None = None,
    tutorial_ids: frozenset[str] = frozenset({"M03"}),
) -> dict[str, Any]:
    """Compute mutually exclusive family counts by lifecycle maturity.

    Each unique non-alias family is placed in its highest verified maturity tier.
    ``release_ready`` requires explicit ``status == "release_ready"`` or a real
    ``evidence_record.json`` with ``proof_replayed_ok`` and
    ``negative_fixture_rejected`` for a race not yet in ``open_races.json``
    (and not superseded by a newer open version of that ``race_id``).
    """
    family_stages: dict[str, str] = {}
    open_race_versions: dict[str, int] = {}
    open_keys: set[tuple[str, int]] = set()
    excluded_aliases = 0
    excluded_superseded = 0

    for r in open_doc.get("races") or []:
        if not isinstance(r, Mapping):
            continue
        if _is_alias_entry(r):
            excluded_aliases += 1
            continue
        act = r.get("activation_status")
        if act is not None and str(act).strip() != "open":
            continue
        rid = str(r.get("race_id") or "").strip()
        ver = _parse_spec_version(r.get("spec_version") if r.get("spec_version") is not None else r.get("version")) or 1
        if not rid:
            continue
        prev_v = open_race_versions.get(rid)
        if prev_v is not None:
            if ver > prev_v:
                excluded_superseded += 1
                open_keys.discard((rid, prev_v))
                open_race_versions[rid] = ver
                open_keys.add((rid, ver))
            else:
                excluded_superseded += 1
            continue
        open_race_versions[rid] = ver
        open_keys.add((rid, ver))
        _promote_family_stage(family_stages, rid, "production_active")

    # Scan real on-disk evidence_record.json files strictly for non-open, non-superseded packages.
    if challenges_dir is not None and challenges_dir.is_dir():
        for ef in sorted(challenges_dir.rglob("evidence_record.json")):
            if ef.is_symlink():
                continue
            try:
                ed = json.loads(ef.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            if not isinstance(ed, Mapping):
                continue
            if _is_alias_entry(ed):
                excluded_aliases += 1
                continue
            rel = ef.relative_to(challenges_dir).parts
            rid = str(ed.get("race_id") or (rel[0] if rel else "")).strip()
            ver = _parse_spec_version(
                ed.get("spec_version")
                if ed.get("spec_version") is not None
                else (ed.get("version") if ed.get("version") is not None else (rel[1] if len(rel) >= 2 else 1))
            )
            if not rid or ver is None:
                continue
            # Exclude tutorials without open competitive contracts from reserve/release counts.
            if rid in tutorial_ids and rid not in open_race_versions:
                continue
            if (rid, ver) in open_keys:
                continue
            if rid in open_race_versions and ver < open_race_versions[rid]:
                # Superseded historical evidence record (e.g. ML111 v1 when v2 is open).
                excluded_superseded += 1
                continue
            # Check explicit evidence status; require both proof_replayed_ok and negative_fixture_rejected for release_ready.
            stage = _evidence_record_maturity(ed)
            if stage is not None and stage != "production_active":
                _promote_family_stage(family_stages, rid, stage)

    # Backlog / portfolio JSONs (NEVER promote portfolio_ready or planned_gen3 to release_ready).
    for doc in (gen2_backlog_doc, gen3_portfolio_doc):
        if not isinstance(doc, Mapping):
            continue
        for f in doc.get("families") or []:
            if not isinstance(f, Mapping):
                continue
            if _is_alias_entry(f):
                excluded_aliases += 1
                continue
            fid = str(f.get("id") or f.get("race_id") or "").strip()
            if not fid:
                continue
            st = str(f.get("status") or "").strip()
            if st == "release_ready":
                # Self-declared backlog/portfolio `status="release_ready"` is advisory only;
                # NEVER promote to `release_ready` without a verified `evidence_record.json`
                # passing proof replay, negative testing, independent review, and release auth!
                if fid not in open_race_versions:
                    _promote_family_stage(family_stages, fid, "specified")
                continue
            has_pkg = bool(
                challenges_dir is not None and (challenges_dir / fid).is_dir()
            )
            stage = _classify_backlog_status(st, has_package_dir=has_pkg)
            if stage is None:
                continue
            # Only treat backlog families as production_active if actually in open_races.json.
            if stage == "production_active" and fid not in open_race_versions:
                stage = "specified"
            _promote_family_stage(family_stages, fid, stage)

    counts = {stage: 0 for stage in LIFECYCLE_STAGES}
    release_ready_ids: list[str] = []
    release_ready_cases_by_family: dict[str, int | None] = {}
    release_ready_cases_unknown = False
    for fid, stage in sorted(family_stages.items()):
        counts[stage] += 1
        if stage == "release_ready":
            release_ready_ids.append(fid)
            case_count: int | None = None
            if challenges_dir is not None and (challenges_dir / fid).is_dir():
                ver_dirs = sorted(
                    p for p in (challenges_dir / fid).iterdir()
                    if p.is_dir() and not p.is_symlink() and _parse_spec_version(p.name) is not None
                )
                if ver_dirs:
                    latest_dir = max(ver_dirs, key=lambda p: _parse_spec_version(p.name) or 0)
                    cases_path = latest_dir / "cases.json"
                    if cases_path.is_file() and not cases_path.is_symlink():
                        try:
                            cdoc = json.loads(cases_path.read_text(encoding="utf-8"))
                            if isinstance(cdoc, Mapping) and isinstance(cdoc.get("cases"), list):
                                case_count = sum(1 for c in cdoc["cases"] if isinstance(c, Mapping))
                        except (OSError, json.JSONDecodeError):
                            case_count = None
            release_ready_cases_by_family[fid] = case_count
            if case_count is None:
                release_ready_cases_unknown = True

    release_ready_cases: int | None = (
        None
        if release_ready_cases_unknown
        else sum(v for v in release_ready_cases_by_family.values() if v is not None)
    )

    return {
        "counts": counts,
        "release_ready_ids": release_ready_ids,
        "release_ready_cases": release_ready_cases,
        "release_ready_cases_by_family": release_ready_cases_by_family,
        "excluded_aliases": excluded_aliases,
        "excluded_superseded": excluded_superseded,
    }


def _load_ledger_from_git(ref: str, rel_path: str = "events/ledger.jsonl") -> list[dict[str, Any]]:
    raw = subprocess.check_output(["git", "show", f"{ref}:{rel_path}"], cwd=REPO_ROOT, text=True)
    return [json.loads(line) for line in raw.splitlines() if line.strip()]


def _load_ledger_from_file(path: Path) -> list[dict[str, Any]]:
    raw = path.read_text(encoding="utf-8")
    return [json.loads(line) for line in raw.splitlines() if line.strip()]


def reconcile_with_snapshot(
    report: Mapping[str, Any],
    snapshot_doc: Mapping[str, Any],
    *,
    pending_pr_count: int | None = None,
) -> dict[str, Any]:
    """Reconcile computed inventory against production ``snapshot["task_index"]``.

    Preserves ``pending_pr_count`` as ``None`` when omitted (never fabricated as ``0``).
    """
    ti = snapshot_doc.get("task_index")
    if isinstance(ti, Mapping):
        tasks = [t for t in (ti.get("tasks") or []) if isinstance(t, Mapping)]
    elif isinstance(ti, list):
        tasks = [t for t in ti if isinstance(t, Mapping)]
    else:
        tasks = []

    ti_assignable = sum(
        1
        for t in tasks
        if t.get("bot_eligible") is True
        and t.get("revoked") is not True
        and str(t.get("status") or "") == "open"
    )
    ti_verified = sum(
        1
        for t in tasks
        if isinstance(t.get("unique_verified_discoveries"), int)
        and not isinstance(t.get("unique_verified_discoveries"), bool)
        and int(t["unique_verified_discoveries"]) > 0
    )
    ti_exhausted = sum(
        1
        for t in tasks
        if str(t.get("saturation_state") or "") == "COMPUTATIONALLY_EXHAUSTED"
        or str(t.get("headroom_status") or "") == "COMPUTATIONALLY_EXHAUSTED"
    )
    ti_revoked = sum(1 for t in tasks if t.get("revoked") is True)
    ti_by_headroom = Counter(str(t.get("headroom_status") or "UNKNOWN") for t in tasks)
    ti_by_saturation = Counter(str(t.get("saturation_state") or "UNKNOWN") for t in tasks)

    inv = report.get("inventory") or {}
    inv_assignable = inv.get("assignable_cases")
    inv_verified = inv.get("verified_with_record")
    inv_exhausted = inv.get("exhausted_cases")

    assignable_delta = (
        int(inv_assignable) - ti_assignable
        if isinstance(inv_assignable, int)
        else None
    )
    verified_record_delta = (
        int(inv_verified) - ti_verified
        if isinstance(inv_verified, int)
        else None
    )
    exhausted_delta = (
        int(inv_exhausted) - ti_exhausted
        if isinstance(inv_exhausted, int)
        else None
    )

    entries = snapshot_doc.get("entries")
    snapshot_entries_count = len(entries) if isinstance(entries, list) else None

    discrepancies: list[str] = []
    if assignable_delta is not None and assignable_delta != 0:
        discrepancies.append(
            f"assignable_cases_mismatch: inventory={inv_assignable}, task_index={ti_assignable}"
        )
    if verified_record_delta is not None and verified_record_delta != 0:
        discrepancies.append(
            f"verified_with_record_mismatch: ledger={inv_verified}, task_index={ti_verified}"
        )
    if exhausted_delta is not None and exhausted_delta != 0:
        discrepancies.append(
            f"exhausted_cases_mismatch: inventory={inv_exhausted}, task_index={ti_exhausted}"
        )

    return {
        "task_index_total": len(tasks),
        "task_index_assignable": ti_assignable,
        "task_index_with_verified_discovery": ti_verified,
        "task_index_computationally_exhausted": ti_exhausted,
        "task_index_revoked": ti_revoked,
        "task_index_by_headroom_status": dict(sorted(ti_by_headroom.items())),
        "task_index_by_saturation_state": dict(sorted(ti_by_saturation.items())),
        "snapshot_entries_count": snapshot_entries_count,
        "pending_pr_count": pending_pr_count,
        "assignable_delta": assignable_delta,
        "verified_record_delta": verified_record_delta,
        "exhausted_delta": exhausted_delta,
        "consistent": len(discrepancies) == 0,
        "discrepancies": discrepancies,
    }


def compute_rolling_reserve_target(
    daily_discovery_velocity: float | None,
    *,
    min_cases: int = MIN_ROLLING_RESERVE_CASES,
    max_cases: int = MAX_ROLLING_RESERVE_CASES,
    slope: float = RESERVE_VELOCITY_SLOPE,
) -> int | None:
    """Scale rolling reserve target to cover 7–14 days of demand, floored at ``min_cases``.

    Returns ``None`` when discovery velocity telemetry is unavailable.
    """
    import math

    if daily_discovery_velocity is None:
        return None
    if daily_discovery_velocity < 0:
        return min_cases
    scaled = math.ceil(slope * daily_discovery_velocity)
    return max(min_cases, min(max_cases, int(scaled)))


def _extract_saturation_keys(saturation_doc: Mapping[str, Any] | None) -> set[tuple[str, int, str]] | None:
    """Extract keys classified as saturated (non-explorable) from a saturation audit."""
    if not isinstance(saturation_doc, Mapping):
        return None
    cases = saturation_doc.get("cases")
    if not isinstance(cases, list):
        return None
    sat: set[tuple[str, int, str]] = set()
    for c in cases:
        if not isinstance(c, Mapping):
            continue
        cls = str(c.get("classification") or "").strip()
        if cls not in ("formally_optimal", "suspected_optimal", "verification_or_infra_blocked"):
            continue
        rid = str(c.get("race_id") or "").strip()
        ver = _parse_spec_version(c.get("spec_version"))
        cid = str(c.get("case_id") or "").strip()
        if rid and ver is not None and cid:
            sat.add((rid, ver, cid))
    return sat


def _classify_delta_bucket(delta: int) -> str:
    if delta == 1:
        return "delta_1"
    if delta <= 5:
        return "delta_2_to_5"
    return "delta_gt_5"


def compute_inventory_report(
    open_doc: dict[str, Any],
    *,
    headroom_doc: dict[str, Any] | None = None,
    ledger_events: list[dict[str, Any]] | None = None,
    reserve_families: int | None = None,
    release_ready_cases: int | None = None,
    family_lifecycle: dict[str, int] | None = None,
    saturation_doc: Mapping[str, Any] | None = None,
    snapshot_doc: dict[str, Any] | None = None,
    pending_pr_count: int | None = None,
    now_utc: datetime | None = None,
    recent_hours: float = 24.0,
    triggers: dict[str, Any] | None = None,
) -> dict[str, Any]:
    trig = {**DEFAULT_TRIGGERS, **(triggers or {})}
    now = now_utc or datetime.now(timezone.utc)

    # Select only current, active, non-alias race versions (exclude aliases & superseded versions).
    selected_races: dict[str, dict[str, Any]] = {}
    excluded_aliases = 0
    excluded_superseded = 0
    for r in open_doc.get("races") or []:
        if not isinstance(r, Mapping):
            continue
        if _is_alias_entry(r):
            excluded_aliases += 1
            continue
        act = r.get("activation_status")
        if act is not None and str(act).strip() != "open":
            continue
        rid = str(r.get("race_id") or "").strip()
        ver = _parse_spec_version(r.get("spec_version") if r.get("spec_version") is not None else r.get("version")) or 1
        if not rid:
            continue
        prev = selected_races.get(rid)
        if prev is not None:
            prev_ver = _parse_spec_version(prev.get("spec_version")) or 1
            if ver > prev_ver:
                excluded_superseded += 1
                selected_races[rid] = dict(r, spec_version=ver)
            else:
                excluded_superseded += 1
        else:
            selected_races[rid] = dict(r, spec_version=ver)

    cases_by_key: dict[tuple[str, int, str], dict[str, Any]] = {}
    assignable_keys: set[tuple[str, int, str]] = set()
    ml_assignable_keys: set[tuple[str, int, str]] = set()
    exhausted_keys: set[tuple[str, int, str]] = set()
    verifier_limited_keys: set[tuple[str, int, str]] = set()
    proven_optimal_keys: set[tuple[str, int, str]] = set()
    has_lb_keys: set[tuple[str, int, str]] = set()
    proved_lbs: dict[tuple[str, int, str], int] = {}
    zero_baseline_or_ref_keys: set[tuple[str, int, str]] = set()

    for rid, r in selected_races.items():
        ver = int(r["spec_version"])
        is_ml = r.get("domain") == "ml" or r.get("source") == "ml_frontier"
        for c in r.get("cases") or []:
            if not isinstance(c, Mapping):
                continue
            if _is_alias_entry(c):
                excluded_aliases += 1
                continue
            cid = str(c.get("case_id") or "").strip()
            if not cid:
                continue
            key = (rid, ver, cid)
            base_cost = int(c["baseline_cost"])
            ref_cost = int(c["reference_cost"])
            cases_by_key[key] = {
                "race_id": rid,
                "spec_version": ver,
                "case_id": cid,
                "checker_family": str(r.get("checker_family") or ""),
                "source": str(r.get("source") or ""),
                "is_ml": is_ml,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "bot_eligible": bool(c.get("bot_eligible", True)),
                "headroom_status": str(c.get("headroom_status") or "HEADROOM_UNKNOWN"),
                "lower_bound": c.get("lower_bound"),
            }
            if base_cost == 0 or ref_cost == 0:
                zero_baseline_or_ref_keys.add(key)
            if cases_by_key[key]["lower_bound"] is not None:
                has_lb_keys.add(key)
                lb_val = _parse_non_negative_int(cases_by_key[key]["lower_bound"])
                if lb_val is not None and str(c.get("lower_bound_status") or "") == "proved":
                    proved_lbs[key] = lb_val
            st = cases_by_key[key]["headroom_status"]
            if st == "PROVEN_OPTIMAL":
                proven_optimal_keys.add(key)
            elif st in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED"):
                verifier_limited_keys.add(key)
            elif st == "COMPUTATIONALLY_EXHAUSTED":
                exhausted_keys.add(key)
            if cases_by_key[key]["bot_eligible"]:
                assignable_keys.add(key)
                if is_ml:
                    ml_assignable_keys.add(key)

    # Supplement from headroom_report.json when available (supports both by_race_id and cases layouts).
    if isinstance(headroom_doc, Mapping):
        hr_entries: list[tuple[tuple[str, int, str], Mapping[str, Any]]] = []
        by_race = headroom_doc.get("by_race_id")
        if isinstance(by_race, Mapping):
            for hr_rid, hr_race in by_race.items():
                if not isinstance(hr_race, Mapping):
                    continue
                rid = str(hr_race.get("race_id") or hr_rid).strip()
                ver = _parse_spec_version(hr_race.get("spec_version"))
                if ver is None:
                    continue
                rcases = hr_race.get("cases")
                if isinstance(rcases, Mapping):
                    for hr_cid, hc in rcases.items():
                        if isinstance(hc, Mapping):
                            cid = str(hc.get("case_id") or hr_cid).strip()
                            hr_entries.append(((rid, ver, cid), hc))
                elif isinstance(rcases, list):
                    for hc in rcases:
                        if isinstance(hc, Mapping):
                            cid = str(hc.get("case_id") or "").strip()
                            hr_entries.append(((rid, ver, cid), hc))
        for hc in headroom_doc.get("cases") or []:
            if not isinstance(hc, Mapping):
                continue
            rid = str(hc.get("race_id") or "").strip()
            ver = _parse_spec_version(hc.get("spec_version"))
            cid = str(hc.get("case_id") or "").strip()
            if rid and ver is not None and cid:
                hr_entries.append(((rid, ver, cid), hc))
        for key, hc in hr_entries:
            if key not in cases_by_key:
                continue
            st = str(hc.get("headroom_status") or "")
            if st == "PROVEN_OPTIMAL":
                proven_optimal_keys.add(key)
            elif st in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED"):
                verifier_limited_keys.add(key)
            elif st == "COMPUTATIONALLY_EXHAUSTED":
                exhausted_keys.add(key)
            if hc.get("lower_bound") is not None:
                has_lb_keys.add(key)
                lb_val = _parse_non_negative_int(hc.get("lower_bound"))
                if lb_val is not None and str(hc.get("lower_bound_status") or "") == "proved":
                    proved_lbs[key] = lb_val

    # Ledger-derived telemetry (None if ledger not supplied).
    verified_with_record: int | None = None
    zero_incumbent_cases: int | None = None
    no_record_count: int | None = None
    fresh_ml_cases: int | None = None
    first_discoveries: int | None = None
    incumbent_improvements: int | None = None
    marginal_improvement_distribution: dict[str, int] | None = None
    recent_marginal_improvement_distribution: dict[str, int] | None = None
    recent_first_discoveries: int | None = None
    recent_repeat_improvements: int | None = None
    recent_marginal_delta_1: int | None = None
    marginal_repeat_share: float | None = None
    distinct_recent_operators: int | None = None
    daily_discovery_velocity: float | None = None
    distinct_productive_cases: int | None = None
    certified_gap_cases: int | None = None
    recordless_saturated_cases: int | None = None
    effective_remaining_cases: int | None = None
    estimated_runway_days: float | None = None
    revoked_records_excluded: int | None = None
    unverified_or_unpublished_excluded: int | None = None
    unmatched_or_superseded_events: int | None = None

    sat_doc_keys = _extract_saturation_keys(saturation_doc)

    if ledger_events is not None:
        cutoff_ts = now.timestamp() - recent_hours * 3600.0
        revoked_event_ids, revoked_entry_ids = _collect_revoked_refs(ledger_events)
        incumbents: dict[tuple[str, int, str], int] = {}
        first_rec_ts: dict[tuple[str, int, str], float] = {}
        all_first = 0
        all_repeat = 0
        all_deltas = {"delta_1": 0, "delta_2_to_5": 0, "delta_gt_5": 0}
        rec_deltas = {"delta_1": 0, "delta_2_to_5": 0, "delta_gt_5": 0}
        rec_first = 0
        rec_repeat = 0
        rec_delta_1 = 0
        recent_ops: set[str] = set()
        revoked_excl = 0
        unauth_excl = 0
        unmatched_excl = 0

        ordered = sorted(
            ledger_events,
            key=lambda e: str(e.get("recorded_at") or e.get("merged_at") or "") if isinstance(e, Mapping) else "",
        )
        for e in ordered:
            if not isinstance(e, Mapping):
                continue
            if e.get("is_fixture"):
                continue
            ev_type = str(e.get("type") or "").strip()
            if ev_type in REVOCATION_EVENT_TYPES:
                continue
            if ev_type and ev_type != "plan_evaluated":
                continue
            eid = str(e.get("event_id") or "").strip()
            entry_id = str(e.get("entry_id") or "").strip()
            if (eid and eid in revoked_event_ids) or (entry_id and entry_id in revoked_entry_ids):
                revoked_excl += 1
                continue
            if e.get("is_revoked") is True or e.get("revoked") is True:
                revoked_excl += 1
                continue

            # Strict 3-tuple matching: (race_id, spec_version, case_id) only.
            rid = str(e.get("race_id") or "").strip()
            ver = _parse_spec_version(e.get("spec_version"))
            cid = str(e.get("case_id") or "").strip()
            if not rid or ver is None or not cid:
                unmatched_excl += 1
                continue
            key = (rid, ver, cid)
            if key not in cases_by_key:
                unmatched_excl += 1
                continue

            # Require explicit verification AND publication evidence.
            if e.get("proof_verified") is not True or not _has_publication_evidence(e):
                unauth_excl += 1
                continue

            # Preserve valid cost == 0 verified records; reject None/bool/negative.
            cost_i = _parse_non_negative_int(e.get("work_cost"))
            if cost_i is None:
                continue

            dt = _parse_iso(e.get("recorded_at") or e.get("merged_at"))
            ts = dt.timestamp() if dt else None
            op = str(e.get("owner_handle") or e.get("owner_id") or "").strip()

            prev = incumbents.get(key)
            if prev is None:
                incumbents[key] = cost_i
                all_first += 1
                if ts is not None:
                    first_rec_ts[key] = ts
                    if ts >= cutoff_ts:
                        rec_first += 1
                        if op:
                            recent_ops.add(op)
            elif cost_i < prev:
                delta = prev - cost_i
                incumbents[key] = cost_i
                all_repeat += 1
                bucket = _classify_delta_bucket(delta)
                all_deltas[bucket] += 1
                if ts is not None and ts >= cutoff_ts:
                    rec_repeat += 1
                    rec_deltas[bucket] += 1
                    if delta == 1:
                        rec_delta_1 += 1
                    if op:
                        recent_ops.add(op)

        zero_incumbent_keys = {k for k, v in incumbents.items() if v == 0} | zero_baseline_or_ref_keys
        verified_with_record = sum(1 for k in assignable_keys if k in incumbents)
        zero_incumbent_cases = sum(1 for k in assignable_keys if k in zero_incumbent_keys)
        no_record_count = len(assignable_keys) - verified_with_record
        excluded_from_effective = (
            proven_optimal_keys | verifier_limited_keys | exhausted_keys | zero_incumbent_keys
        )
        fresh_ml_cases = sum(
            1 for k in ml_assignable_keys if k not in incumbents and k not in excluded_from_effective
        )
        effective_remaining_cases = sum(
            1 for k in assignable_keys if k not in incumbents and k not in excluded_from_effective
        )
        first_discoveries = all_first
        incumbent_improvements = all_repeat
        marginal_improvement_distribution = all_deltas
        recent_marginal_improvement_distribution = rec_deltas
        recent_first_discoveries = rec_first
        recent_repeat_improvements = rec_repeat
        recent_marginal_delta_1 = rec_delta_1
        marginal_repeat_share = round(rec_delta_1 / rec_repeat, 4) if rec_repeat > 0 else None
        distinct_recent_operators = len(recent_ops) if (rec_first + rec_repeat) > 0 else None
        daily_rate = rec_first * (24.0 / recent_hours) if recent_hours > 0 else 0.0
        daily_discovery_velocity = round(daily_rate, 2) if recent_hours > 0 else None
        estimated_runway_days = round(effective_remaining_cases / daily_rate, 2) if daily_rate > 0 else None
        distinct_productive_cases = sum(
            1 for k, best in incumbents.items() if best < cases_by_key[k]["reference_cost"]
        )
        if headroom_doc is not None or proved_lbs:
            certified_gap_cases = sum(
                1
                for k, lb in proved_lbs.items()
                if (incumbents[k] if k in incumbents else cases_by_key[k]["reference_cost"]) > lb
            )
        base_sat_keys = proven_optimal_keys | verifier_limited_keys | exhausted_keys | zero_baseline_or_ref_keys
        if sat_doc_keys is not None:
            base_sat_keys = base_sat_keys | (sat_doc_keys & set(cases_by_key))
        recordless_saturated_cases = sum(1 for k in base_sat_keys if k not in incumbents)
        revoked_records_excluded = revoked_excl
        unverified_or_unpublished_excluded = unauth_excl
        unmatched_or_superseded_events = unmatched_excl

    target_reserve_cases = compute_rolling_reserve_target(daily_discovery_velocity)
    reserve_deficit_cases: int | None = (
        max(0, target_reserve_cases - release_ready_cases)
        if release_ready_cases is not None and target_reserve_cases is not None
        else None
    )
    reserve_coverage_ratio: float | None = (
        round(release_ready_cases / target_reserve_cases, 3)
        if release_ready_cases is not None and target_reserve_cases is not None and target_reserve_cases > 0
        else None
    )

    alerts: list[dict[str, Any]] = []
    if fresh_ml_cases is not None and fresh_ml_cases < trig["min_fresh_ml_cases"]:
        alerts.append({
            "code": "LOW_FRESH_ML_CASES",
            "value": fresh_ml_cases,
            "threshold": trig["min_fresh_ml_cases"],
        })
    if reserve_families is not None and reserve_families < trig["min_reserve_families"]:
        alerts.append({
            "code": "LOW_RESERVE_FAMILIES",
            "value": reserve_families,
            "threshold": trig["min_reserve_families"],
        })
    if (
        release_ready_cases is not None
        and target_reserve_cases is not None
        and release_ready_cases < target_reserve_cases
    ):
        alerts.append({
            "code": "LOW_RESERVE_CASES",
            "value": release_ready_cases,
            "threshold": target_reserve_cases,
        })
    if estimated_runway_days is not None and estimated_runway_days < trig["min_runway_days"]:
        alerts.append({
            "code": "LOW_RUNWAY_DAYS",
            "value": estimated_runway_days,
            "threshold": trig["min_runway_days"],
        })
    if marginal_repeat_share is not None and marginal_repeat_share >= trig["marginal_repeat_share_warn"]:
        alerts.append({
            "code": "HIGH_MARGINAL_REPEAT_SHARE",
            "value": marginal_repeat_share,
            "threshold": trig["marginal_repeat_share_warn"],
        })

    if release_ready_cases is None or target_reserve_cases is None or fresh_ml_cases is None:
        recommended_action = "unknown"
    elif release_ready_cases < target_reserve_cases and (
        release_ready_cases == 0
        or (effective_remaining_cases is not None and effective_remaining_cases < target_reserve_cases)
        or fresh_ml_cases < trig["min_fresh_ml_cases"]
        or (estimated_runway_days is not None and estimated_runway_days < trig["min_runway_days"])
    ):
        recommended_action = "replenish_now"
    elif (
        release_ready_cases < target_reserve_cases
        or (estimated_runway_days is not None and estimated_runway_days < trig["min_runway_days"])
        or (marginal_repeat_share is not None and marginal_repeat_share >= trig["marginal_repeat_share_warn"])
    ):
        recommended_action = "stage_next_batch"
    else:
        recommended_action = "healthy"

    by_status = Counter(c["headroom_status"] for c in cases_by_key.values())
    by_verifier_family: dict[str, dict[str, int | None]] = {}
    for k, cinfo in cases_by_key.items():
        vf = str(cinfo.get("checker_family") or "unknown")
        bucket = by_verifier_family.setdefault(vf, {"total": 0, "assignable": 0, "verified": 0 if ledger_events is not None else None, "unbeaten": 0 if ledger_events is not None else None})
        bucket["total"] = int(bucket["total"] or 0) + 1
        if k in assignable_keys:
            bucket["assignable"] = int(bucket["assignable"] or 0) + 1
            if ledger_events is not None:
                if k in incumbents:
                    bucket["verified"] = int(bucket["verified"] or 0) + 1
                else:
                    bucket["unbeaten"] = int(bucket["unbeaten"] or 0) + 1

    classical_assignable_keys = assignable_keys - ml_assignable_keys
    ml_vs_classical: dict[str, dict[str, int | None]] = {
        "ml_frontier": {
            "assignable": len(ml_assignable_keys),
            "verified": sum(1 for k in ml_assignable_keys if k in incumbents) if ledger_events is not None else None,
            "unbeaten": sum(1 for k in ml_assignable_keys if k not in incumbents) if ledger_events is not None else None,
        },
        "classical": {
            "assignable": len(classical_assignable_keys),
            "verified": sum(1 for k in classical_assignable_keys if k in incumbents) if ledger_events is not None else None,
            "unbeaten": sum(1 for k in classical_assignable_keys if k not in incumbents) if ledger_events is not None else None,
        },
    }

    case_depth_buckets: dict[str, int | None]
    distinct_operators_total: int | None
    burst_velocity_6h: float | None
    if ledger_events is None:
        case_depth_buckets = {"zero_record": None, "one_record": None, "multi_improvement": None}
        distinct_operators_total = None
        burst_velocity_6h = None
    else:
        ev_cnt: Counter[tuple[str, int, str]] = Counter()
        all_ops: set[str] = set()
        burst_6h = 0
        cutoff_6h = now.timestamp() - 6.0 * 3600.0
        seen_first_6h: set[tuple[str, int, str]] = set()
        for e in ledger_events:
            if not isinstance(e, Mapping) or e.get("type") != "plan_evaluated":
                continue
            eid = str(e.get("event_id") or "").strip()
            if eid in revoked_event_ids or e.get("proof_verified") is not True or not _has_publication_evidence(e):
                continue
            rid = str(e.get("race_id") or "").strip()
            ver = _parse_spec_version(e.get("spec_version"))
            cid = str(e.get("case_id") or "").strip()
            if not rid or ver is None or not cid:
                continue
            k = (rid, ver, cid)
            if k not in cases_by_key:
                continue
            ev_cnt[k] += 1
            op = str(e.get("owner_handle") or e.get("owner_id") or "").strip()
            if op:
                all_ops.add(op)
            dt = _parse_iso(e.get("recorded_at") or e.get("merged_at"))
            if dt is not None and dt.timestamp() >= cutoff_6h and k not in seen_first_6h and first_rec_ts.get(k, 0.0) >= cutoff_6h:
                seen_first_6h.add(k)
                burst_6h += 1
        case_depth_buckets = {
            "zero_record": sum(1 for k in assignable_keys if ev_cnt[k] == 0),
            "one_record": sum(1 for k in assignable_keys if ev_cnt[k] == 1),
            "multi_improvement": sum(1 for k in assignable_keys if ev_cnt[k] >= 2),
        }
        distinct_operators_total = len(all_ops)
        burst_velocity_6h = round(burst_6h * 4.0, 2)

    report: dict[str, Any] = {
        "schema_version": "rtz-inventory-replenishment-v3",
        "generated_at": now.isoformat().replace("+00:00", "Z"),
        "window_hours": recent_hours,
        "inventory": {
            "open_races": len(selected_races),
            "total_open_cases": len(cases_by_key),
            "assignable_cases": len(assignable_keys),
            "assignable_cases_excluding_zero_incumbent": (
                len(assignable_keys) - zero_incumbent_cases
                if zero_incumbent_cases is not None
                else None
            ),
            "ml_assignable_cases": len(ml_assignable_keys),
            "ml_vs_classical": ml_vs_classical,
            "by_verifier_family": dict(sorted(by_verifier_family.items())),
            "case_depth_buckets": case_depth_buckets,
            "distinct_operators_total": distinct_operators_total,
            "verified_with_record": verified_with_record,
            "zero_incumbent_cases": zero_incumbent_cases,
            "assignable_terminology_note": (
                "assignable_cases is the static open-contract count; "
                "production task_index excludes zero_incumbent_cases where strict improvement (< 0) is impossible."
            ),
            "no_record_count": no_record_count,
            "fresh_ml_cases": fresh_ml_cases,
            "effective_remaining_cases": effective_remaining_cases,
            "proven_optimal_cases": len(proven_optimal_keys),
            "exhausted_cases": len(exhausted_keys),
            "verifier_limited_cases": len(verifier_limited_keys),
            "lower_bound_coverage_cases": len(has_lb_keys),
            "certified_gap_cases": certified_gap_cases,
            "distinct_productive_cases": distinct_productive_cases,
            "recordless_saturated_cases": recordless_saturated_cases,
            "reserve_families": reserve_families,
            "release_ready_cases": release_ready_cases,
            "target_reserve_cases": target_reserve_cases,
            "reserve_deficit_cases": reserve_deficit_cases,
            "family_lifecycle": family_lifecycle,
            "excluded_aliases": excluded_aliases,
            "excluded_superseded": excluded_superseded,
            "revoked_records_excluded": revoked_records_excluded,
            "unverified_or_unpublished_excluded": unverified_or_unpublished_excluded,
            "unmatched_or_superseded_events": unmatched_or_superseded_events,
            "pending_only_cases": pending_pr_count,  # None unless live PR queue count supplied.
            "avg_publication_delay_seconds": None,  # Requires live queue timestamps.
            "by_headroom_status": dict(sorted(by_status.items())),
        },
        "velocity": {
            "first_discoveries": first_discoveries,
            "incumbent_improvements": incumbent_improvements,
            "marginal_improvement_distribution": marginal_improvement_distribution,
            "recent_first_discoveries": recent_first_discoveries,
            "recent_repeat_improvements": recent_repeat_improvements,
            "recent_marginal_delta_1": recent_marginal_delta_1,
            "recent_marginal_improvement_distribution": recent_marginal_improvement_distribution,
            "marginal_repeat_share": marginal_repeat_share,
            "distinct_recent_operators": distinct_recent_operators,
            "daily_discovery_velocity": daily_discovery_velocity,
            "burst_velocity_6h_annualized_daily": burst_velocity_6h,
            "estimated_runway_days": estimated_runway_days,
        },
        "rolling_reserve": {
            "min_target_cases": MIN_ROLLING_RESERVE_CASES,
            "max_target_cases": MAX_ROLLING_RESERVE_CASES,
            "velocity_slope": RESERVE_VELOCITY_SLOPE,
            "daily_discovery_velocity": daily_discovery_velocity,
            "target_reserve_cases": target_reserve_cases,
            "release_ready_cases": release_ready_cases,
            "reserve_deficit_cases": reserve_deficit_cases,
            "reserve_coverage_ratio": reserve_coverage_ratio,
            "recommended_action": recommended_action,
        },
        "recommended_action": recommended_action,
        "snapshot_reconciliation": None,
        "triggers": trig,
        "alerts": alerts,
        "replenishment_needed": len(alerts) > 0,
    }
    if snapshot_doc is not None:
        report["snapshot_reconciliation"] = reconcile_with_snapshot(
            report,
            snapshot_doc,
            pending_pr_count=pending_pr_count,
        )
    return report


def _load_optional_json(path: Path) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def _count_reserve_families(open_doc: Mapping[str, Any] | None = None) -> int:
    """Strictly count ``release_ready`` families (never ``portfolio_ready`` or ``planned_gen3``)."""
    eff_open = open_doc if open_doc is not None else (_load_optional_json(OPEN_RACES_PATH) or {})
    lifecycle = compute_family_lifecycle(
        eff_open,
        challenges_dir=CHALLENGES_DIR,
        gen2_backlog_doc=_load_optional_json(GEN2_BACKLOG_PATH),
        gen3_portfolio_doc=_load_optional_json(GEN3_PORTFOLIO_PATH),
    )
    return int(lifecycle["counts"]["release_ready"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compute Race to Zero inventory & replenishment telemetry.")
    parser.add_argument("--ledger-file", type=Path, help="Path to events/ledger.jsonl")
    parser.add_argument("--ledger-git-ref", type=str, help="Git ref containing events/ledger.jsonl")
    parser.add_argument("--snapshot-file", type=Path, help="Optional snapshot.json for task_index reconciliation")
    parser.add_argument("--saturation-file", type=Path, help="Optional saturation_classification.json path")
    parser.add_argument("--hours", type=float, default=24.0, help="Lookback window for velocity metrics")
    parser.add_argument("--pending-pr-count", type=int, default=None, help="Optional live open submission PR count")
    parser.add_argument("--write", type=Path, help="Optional JSON output path")
    args = parser.parse_args(argv)

    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    headroom_doc = _load_optional_json(HEADROOM_PATH)
    snapshot_doc = _load_optional_json(args.snapshot_file) if args.snapshot_file else None
    sat_path = args.saturation_file if args.saturation_file else SATURATION_CLASSIFICATION_PATH
    saturation_doc = _load_optional_json(sat_path)
    ledger_events = None
    if args.ledger_file:
        ledger_events = _load_ledger_from_file(args.ledger_file)
    elif args.ledger_git_ref:
        ledger_events = _load_ledger_from_git(args.ledger_git_ref)

    lifecycle = compute_family_lifecycle(
        open_doc,
        challenges_dir=CHALLENGES_DIR,
        gen2_backlog_doc=_load_optional_json(GEN2_BACKLOG_PATH),
        gen3_portfolio_doc=_load_optional_json(GEN3_PORTFOLIO_PATH),
    )

    report = compute_inventory_report(
        open_doc,
        headroom_doc=headroom_doc,
        ledger_events=ledger_events,
        reserve_families=lifecycle["counts"]["release_ready"],
        release_ready_cases=lifecycle["release_ready_cases"],
        family_lifecycle=lifecycle["counts"],
        saturation_doc=saturation_doc,
        snapshot_doc=snapshot_doc,
        pending_pr_count=args.pending_pr_count,
        recent_hours=args.hours,
    )
    text = json.dumps(report, indent=2) + "\n"
    if args.write:
        args.write.parent.mkdir(parents=True, exist_ok=True)
        args.write.write_text(text, encoding="utf-8")
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
