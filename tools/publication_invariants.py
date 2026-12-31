#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib publication integrity invariants comparing authoritative vs candidate snapshots.

Prevents silent regressions when publishing `competition-data` (for example,
stale `main`-branch defaults overwriting live timestamps, lost ledger entries,
vanishing moderation evidence, dropped contributor/optimiser lineage, resets of
transparency metadata, or accidental publication of dev fixtures).

Usage:
    python3 -m tools.publication_invariants \\
        --prev-git origin/competition-data:snapshots/public/snapshot.json \\
        --next snapshots/public/snapshot.json
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Mapping, Sequence

HISTORICAL_DEFAULT_GENERATED_AT = "2026-12-28T13:00:00Z"
HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC = "2026-12-29T11:19:18Z"
HISTORICAL_DEFAULTS: frozenset[str] = frozenset(
    {
        HISTORICAL_DEFAULT_GENERATED_AT,
        HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC,
    }
)

MODERATION_ACTIVE_STATES: frozenset[str] = frozenset({"fresh", "loaded", "ok", "available"})
MODERATION_LOST_STATES: frozenset[str] = frozenset({"unavailable", "missing", "unknown", ""})
TRANSPARENCY_UNSIGNED_STATES: frozenset[str] = frozenset(
    {"unsigned_genesis", "unsigned", "missing", "unavailable", ""}
)

CONTRIBUTOR_MONOTONIC_FIELDS: tuple[str, ...] = (
    "proved_steps",
    "lower_bound_steps",
    "assists",
    "reproductions",
    "confirmed_bugs",
    "total_points",
    "direct_human_points",
    "ai_assisted_points",
    "agent_points",
)

# Fixture mode violations are NEVER overridable via --allow-recovery-override.
NON_OVERRIDABLE_CODES: frozenset[str] = frozenset(
    {
        "FIXTURE_MODE_NOT_PRODUCTION",
        "OPTIMISER_FIXTURE_MODE_NOT_PRODUCTION",
    }
)


def parse_iso_utc(raw: Any) -> datetime | None:
    """Parse an ISO-8601 UTC timestamp string into a timezone-aware datetime."""
    if not isinstance(raw, str) or not raw.strip():
        return None
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _norm_utc_str(raw: Any) -> str | None:
    dt = parse_iso_utc(raw)
    if dt is None:
        return None
    return dt.strftime("%Y-%m-%dT%H:%M:%SZ")


def _extract_nested(obj: Mapping[str, Any] | None, path: Sequence[str]) -> Any:
    cur: Any = obj
    for key in path:
        if not isinstance(cur, Mapping):
            return None
        cur = cur.get(key)
    return cur


def _item_key(item: Any, keys: Sequence[str]) -> str | None:
    if not isinstance(item, Mapping):
        return None
    for k in keys:
        val = item.get(k)
        if val is not None and str(val).strip() != "":
            return str(val).strip()
    return None


def _violation(code: str, field: str, message: str, *, prev: Any = None, next_val: Any = None) -> dict[str, Any]:
    out: dict[str, Any] = {
        "code": code,
        "field": field,
        "message": message,
        "severity": "error",
    }
    if prev is not None:
        out["prev"] = prev
    if next_val is not None:
        out["next"] = next_val
    return out


def _warning(code: str, field: str, message: str, *, prev: Any = None, next_val: Any = None) -> dict[str, Any]:
    out: dict[str, Any] = {
        "code": code,
        "field": field,
        "message": message,
        "severity": "warning",
    }
    if prev is not None:
        out["prev"] = prev
    if next_val is not None:
        out["next"] = next_val
    return out


def _check_timestamp_monotonic(
    violations: list[dict[str, Any]],
    prev_snap: Mapping[str, Any],
    next_snap: Mapping[str, Any],
    *,
    code: str,
    field: str,
    path: Sequence[str],
    max_skew_seconds: int = 0,
) -> None:
    prev_raw = _extract_nested(prev_snap, path)
    next_raw = _extract_nested(next_snap, path)
    prev_dt = parse_iso_utc(prev_raw)
    if prev_dt is None:
        return
    next_dt = parse_iso_utc(next_raw)
    if next_dt is None:
        violations.append(
            _violation(
                code,
                field,
                f"Timestamp {field} disappeared or became invalid (was {prev_raw!r}, now {next_raw!r}).",
                prev=prev_raw,
                next_val=next_raw,
            )
        )
        return
    delta_s = (prev_dt - next_dt).total_seconds()
    if delta_s > max_skew_seconds:
        violations.append(
            _violation(
                code,
                field,
                f"Timestamp {field} regressed by {int(delta_s)}s (from {prev_raw!r} to {next_raw!r}).",
                prev=prev_raw,
                next_val=next_raw,
            )
        )


def _check_id_set_monotonic(
    violations: list[dict[str, Any]],
    *,
    prev_items: Any,
    next_items: Any,
    id_keys: Sequence[str],
    count_code: str,
    loss_code: str,
    field: str,
) -> None:
    prev_list = prev_items if isinstance(prev_items, list) else []
    next_list = next_items if isinstance(next_items, list) else []
    if len(next_list) < len(prev_list):
        violations.append(
            _violation(
                count_code,
                field,
                f"{field} count dropped from {len(prev_list)} to {len(next_list)}.",
                prev=len(prev_list),
                next_val=len(next_list),
            )
        )
    prev_ids = {k for item in prev_list if (k := _item_key(item, id_keys)) is not None}
    next_ids = {k for item in next_list if (k := _item_key(item, id_keys)) is not None}
    missing = sorted(prev_ids - next_ids)
    if missing:
        sample = missing[:10]
        violations.append(
            _violation(
                loss_code,
                field,
                f"{field} lost {len(missing)} existing ID(s): sample={sample}.",
                prev=len(prev_ids),
                next_val=len(next_ids),
            )
        )


def assess_transparency_coverage(snapshot: Mapping[str, Any]) -> dict[str, Any]:
    """Audit transparency log metadata against ledger entries without hiding gaps."""
    entries = snapshot.get("entries")
    entry_count = len(entries) if isinstance(entries, list) else 0
    tr = snapshot.get("transparency")
    tr_map = tr if isinstance(tr, Mapping) else {}
    tree_size = tr_map.get("tree_size")
    sig_status = tr_map.get("signature_status")
    sig_norm = sig_status.strip().lower() if isinstance(sig_status, str) else ""

    tree_empty = not isinstance(tree_size, int) or isinstance(tree_size, bool) or tree_size == 0
    sig_unsigned = sig_norm in TRANSPARENCY_UNSIGNED_STATES

    if entry_count == 0 and tree_size == 0 and sig_norm == "unsigned_genesis":
        return {
            "status": "empty_genesis_ok",
            "entry_count": 0,
            "tree_size": 0,
            "signature_status": sig_status,
            "signature_coverage_missing": False,
            "message": "Empty ledger with unsigned_genesis transparency state (tree_size=0) is valid.",
        }

    if entry_count > 0 and (tree_empty or sig_unsigned):
        return {
            "status": "populated_ledger_unsigned",
            "entry_count": entry_count,
            "tree_size": tree_size,
            "signature_status": sig_status,
            "signature_coverage_missing": True,
            "message": (
                f"Populated ledger ({entry_count} entries) lacks transparency signature coverage "
                f"(tree_size={tree_size!r}, signature_status={sig_status!r})."
            ),
        }

    if entry_count > 0 and isinstance(tree_size, int) and not isinstance(tree_size, bool) and tree_size < entry_count:
        return {
            "status": "populated_ledger_partial_tree",
            "entry_count": entry_count,
            "tree_size": tree_size,
            "signature_status": sig_status,
            "signature_coverage_missing": True,
            "message": (
                f"Transparency tree_size ({tree_size}) is behind populated ledger count ({entry_count})."
            ),
        }

    return {
        "status": "covered" if entry_count > 0 else "non_empty_tree",
        "entry_count": entry_count,
        "tree_size": tree_size,
        "signature_status": sig_status,
        "signature_coverage_missing": False,
        "message": "Transparency metadata covers current ledger entries.",
    }


def evaluate_publication_invariants(
    prev_snapshot: Mapping[str, Any] | None,
    next_snapshot: Mapping[str, Any],
    *,
    allow_moderation_unavailable: bool = False,
    allow_recovery_override: str | None = None,
    max_timestamp_skew_seconds: int = 0,
    strict_transparency_coverage: bool = False,
) -> dict[str, Any]:
    """Evaluate all hard publication integrity invariants.

    Returns a structured JSON-serializable report dict with `ok`, `violations`,
    `warnings`, `overridden_violations`, `accepted_overrides`, and
    `transparency_audit`.
    """
    violations: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []
    accepted_overrides: list[str] = []

    override_reason = (allow_recovery_override or "").strip() or None
    if allow_recovery_override is not None and override_reason is None:
        violations.append(
            _violation(
                "EMPTY_RECOVERY_OVERRIDE_REASON",
                "allow_recovery_override",
                "--allow-recovery-override requires a non-empty audit reason.",
            )
        )

    # 1. Production fixture_mode gate (always enforced, even without prev_snapshot).
    next_fixture_mode = next_snapshot.get("fixture_mode")
    if next_fixture_mode != "production":
        violations.append(
            _violation(
                "FIXTURE_MODE_NOT_PRODUCTION",
                "fixture_mode",
                f"Refusing to publish non-production fixture_mode={next_fixture_mode!r}.",
                next_val=next_fixture_mode,
            )
        )
    od_next_raw = next_snapshot.get("optimiser_discovery")
    if isinstance(od_next_raw, Mapping) and "fixture_mode" in od_next_raw:
        od_fm = od_next_raw.get("fixture_mode")
        if od_fm != "production":
            violations.append(
                _violation(
                    "OPTIMISER_FIXTURE_MODE_NOT_PRODUCTION",
                    "optimiser_discovery.fixture_mode",
                    f"Refusing to publish non-production optimiser_discovery.fixture_mode={od_fm!r}.",
                    next_val=od_fm,
                )
            )

    # 2. Transparency coverage audit (explicitly flag populated unsigned ledgers; never hide).
    tr_audit = assess_transparency_coverage(next_snapshot)
    if tr_audit["signature_coverage_missing"]:
        if strict_transparency_coverage:
            violations.append(
                _violation(
                    "TRANSPARENCY_SIGNATURE_COVERAGE_MISSING",
                    "transparency",
                    tr_audit["message"],
                    next_val={
                        "entry_count": tr_audit["entry_count"],
                        "tree_size": tr_audit["tree_size"],
                        "signature_status": tr_audit["signature_status"],
                    },
                )
            )
        else:
            warnings.append(
                _warning(
                    "TRANSPARENCY_SIGNATURE_COVERAGE_MISSING",
                    "transparency",
                    tr_audit["message"],
                    next_val={
                        "entry_count": tr_audit["entry_count"],
                        "tree_size": tr_audit["tree_size"],
                        "signature_status": tr_audit["signature_status"],
                    },
                )
            )

    # 3. Historical default timestamp check even without prev when newer scientific data exists.
    next_gen_norm = _norm_utc_str(next_snapshot.get("generated_at"))
    next_comm_norm = _norm_utc_str(_extract_nested(next_snapshot, ("community", "last_synced_utc")))
    next_sci_dt = parse_iso_utc(next_snapshot.get("last_scientific_record_utc"))
    hist_gen_dt = parse_iso_utc(HISTORICAL_DEFAULT_GENERATED_AT)
    if prev_snapshot is None:
        if next_gen_norm == HISTORICAL_DEFAULT_GENERATED_AT and next_sci_dt is not None and hist_gen_dt is not None and next_sci_dt > hist_gen_dt:
            violations.append(
                _violation(
                    "HISTORICAL_DEFAULT_GENERATED_AT",
                    "generated_at",
                    f"Candidate uses historical default generated_at={HISTORICAL_DEFAULT_GENERATED_AT!r} despite newer last_scientific_record_utc={next_snapshot.get('last_scientific_record_utc')!r}.",
                    next_val=next_snapshot.get("generated_at"),
                )
            )
    else:
        prev_gen_norm = _norm_utc_str(prev_snapshot.get("generated_at"))
        prev_comm_norm = _norm_utc_str(_extract_nested(prev_snapshot, ("community", "last_synced_utc")))
        if next_gen_norm == HISTORICAL_DEFAULT_GENERATED_AT and prev_gen_norm != HISTORICAL_DEFAULT_GENERATED_AT:
            violations.append(
                _violation(
                    "HISTORICAL_DEFAULT_GENERATED_AT",
                    "generated_at",
                    f"Candidate reverted generated_at to historical default {HISTORICAL_DEFAULT_GENERATED_AT!r} (was {prev_snapshot.get('generated_at')!r}).",
                    prev=prev_snapshot.get("generated_at"),
                    next_val=next_snapshot.get("generated_at"),
                )
            )
        if next_comm_norm == HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC and prev_comm_norm != HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC:
            violations.append(
                _violation(
                    "HISTORICAL_DEFAULT_COMMUNITY_SYNCED",
                    "community.last_synced_utc",
                    f"Candidate reverted community.last_synced_utc to historical default {HISTORICAL_DEFAULT_COMMUNITY_SYNCED_UTC!r} (was {_extract_nested(prev_snapshot, ('community', 'last_synced_utc'))!r}).",
                    prev=_extract_nested(prev_snapshot, ("community", "last_synced_utc")),
                    next_val=_extract_nested(next_snapshot, ("community", "last_synced_utc")),
                )
            )

        # 4. Monotonic timestamp checks across all authoritative clocks.
        ts_checks: tuple[tuple[str, str, tuple[str, ...]], ...] = (
            ("TIMESTAMP_REGRESSION_GENERATED_AT", "generated_at", ("generated_at",)),
            ("TIMESTAMP_REGRESSION_LAST_SYNCED_UTC", "last_synced_utc", ("last_synced_utc",)),
            (
                "TIMESTAMP_REGRESSION_COMMUNITY_LAST_SYNCED_UTC",
                "community.last_synced_utc",
                ("community", "last_synced_utc"),
            ),
            (
                "TIMESTAMP_REGRESSION_LIVE_ACTIVITY_SYNCED_UTC",
                "community.live_activity_synced_utc",
                ("community", "live_activity_synced_utc"),
            ),
            (
                "TIMESTAMP_REGRESSION_MODERATION_LAST_SCAN_UTC",
                "community.moderation_last_scan_utc",
                ("community", "moderation_last_scan_utc"),
            ),
        )
        for code, field, path in ts_checks:
            _check_timestamp_monotonic(
                violations,
                prev_snapshot,
                next_snapshot,
                code=code,
                field=field,
                path=path,
                max_skew_seconds=max_timestamp_skew_seconds,
            )

        # Optional nested clocks (only enforced if populated in prev).
        _check_timestamp_monotonic(
            violations,
            prev_snapshot,
            next_snapshot,
            code="TIMESTAMP_REGRESSION_RESEARCH_ISSUES_SYNCED_UTC",
            field="community.research_issues.last_synced_utc",
            path=("community", "research_issues", "last_synced_utc"),
            max_skew_seconds=max_timestamp_skew_seconds,
        )
        _check_timestamp_monotonic(
            violations,
            prev_snapshot,
            next_snapshot,
            code="TIMESTAMP_REGRESSION_TASK_INDEX_GENERATED_AT",
            field="task_index.generated_at",
            path=("task_index", "generated_at"),
            max_skew_seconds=max_timestamp_skew_seconds,
        )

        # 5. Verified ledger entries monotonicity (count + exact IDs).
        _check_id_set_monotonic(
            violations,
            prev_items=prev_snapshot.get("entries"),
            next_items=next_snapshot.get("entries"),
            id_keys=("id", "entry_id"),
            count_code="ENTRY_COUNT_REGRESSION",
            loss_code="ENTRY_ID_LOSS",
            field="entries",
        )

        # 6. Activated open_races ID monotonicity.
        _check_id_set_monotonic(
            violations,
            prev_items=prev_snapshot.get("open_races"),
            next_items=next_snapshot.get("open_races"),
            id_keys=("id", "race_id"),
            count_code="OPEN_RACE_COUNT_REGRESSION",
            loss_code="OPEN_RACE_ID_LOSS",
            field="open_races",
        )

        # 7. Moderation evidence continuity (fail-closed unless emergency flag supplied).
        prev_mod_state_raw = _extract_nested(prev_snapshot, ("community", "moderation_state"))
        next_mod_state_raw = _extract_nested(next_snapshot, ("community", "moderation_state"))
        prev_mod_state = prev_mod_state_raw.strip().lower() if isinstance(prev_mod_state_raw, str) else ""
        next_mod_state = next_mod_state_raw.strip().lower() if isinstance(next_mod_state_raw, str) else ""
        prev_safety_unavail = _extract_nested(prev_snapshot, ("community", "safety_state_unavailable"))
        next_safety_unavail = _extract_nested(next_snapshot, ("community", "safety_state_unavailable"))
        prev_mod_cov = _extract_nested(prev_snapshot, ("community", "moderation_coverage_complete"))
        next_mod_cov = _extract_nested(next_snapshot, ("community", "moderation_coverage_complete"))

        mod_issues: list[dict[str, Any]] = []
        if prev_mod_state in MODERATION_ACTIVE_STATES and (next_mod_state_raw is None or next_mod_state in MODERATION_LOST_STATES):
            mod_issues.append(
                _violation(
                    "MODERATION_EVIDENCE_LOST",
                    "community.moderation_state",
                    f"Moderation evidence disappeared (was {prev_mod_state_raw!r}, now {next_mod_state_raw!r}).",
                    prev=prev_mod_state_raw,
                    next_val=next_mod_state_raw,
                )
            )
        elif prev_safety_unavail is False and next_safety_unavail is True:
            mod_issues.append(
                _violation(
                    "MODERATION_EVIDENCE_LOST",
                    "community.safety_state_unavailable",
                    "community.safety_state_unavailable flipped from False to True.",
                    prev=prev_safety_unavail,
                    next_val=next_safety_unavail,
                )
            )
        if prev_mod_cov is True and next_mod_cov is None:
            mod_issues.append(
                _violation(
                    "MODERATION_COVERAGE_LOST",
                    "community.moderation_coverage_complete",
                    "community.moderation_coverage_complete disappeared (was True, now None).",
                    prev=prev_mod_cov,
                    next_val=next_mod_cov,
                )
            )
        if mod_issues:
            if allow_moderation_unavailable:
                accepted_overrides.append("allow_moderation_unavailable")
                for iss in mod_issues:
                    warnings.append(
                        _warning(
                            iss["code"],
                            iss["field"],
                            f"[OVERRIDDEN via --allow-moderation-unavailable] {iss['message']}",
                            prev=iss.get("prev"),
                            next_val=iss.get("next"),
                        )
                    )
            else:
                violations.extend(mod_issues)

        # 8. Contributor attribution count & per-contributor monotonic counters.
        prev_contribs = prev_snapshot.get("contributors")
        next_contribs = next_snapshot.get("contributors")
        prev_c_list = prev_contribs if isinstance(prev_contribs, list) else []
        next_c_list = next_contribs if isinstance(next_contribs, list) else []
        if len(next_c_list) < len(prev_c_list):
            violations.append(
                _violation(
                    "CONTRIBUTOR_COUNT_REGRESSION",
                    "contributors",
                    f"Contributor count dropped from {len(prev_c_list)} to {len(next_c_list)}.",
                    prev=len(prev_c_list),
                    next_val=len(next_c_list),
                )
            )
        prev_c_map: dict[str, Mapping[str, Any]] = {}
        for row in prev_c_list:
            k = _item_key(row, ("owner_id", "owner_handle"))
            if k is not None and isinstance(row, Mapping):
                prev_c_map[k] = row
        next_c_map: dict[str, Mapping[str, Any]] = {}
        for row in next_c_list:
            k = _item_key(row, ("owner_id", "owner_handle"))
            if k is not None and isinstance(row, Mapping):
                next_c_map[k] = row
        missing_c = sorted(set(prev_c_map) - set(next_c_map))
        if missing_c:
            violations.append(
                _violation(
                    "CONTRIBUTOR_ATTRIBUTION_LOSS",
                    "contributors",
                    f"Lost contributor attribution record(s): sample={missing_c[:10]}.",
                    prev=len(prev_c_map),
                    next_val=len(next_c_map),
                )
            )
        for cid in sorted(set(prev_c_map) & set(next_c_map)):
            pr, nr = prev_c_map[cid], next_c_map[cid]
            for fld in CONTRIBUTOR_MONOTONIC_FIELDS:
                pv, nv = pr.get(fld), nr.get(fld)
                if isinstance(pv, (int, float)) and not isinstance(pv, bool):
                    if not isinstance(nv, (int, float)) or isinstance(nv, bool) or nv < pv:
                        handle = pr.get("owner_handle") or cid
                        violations.append(
                            _violation(
                                "CONTRIBUTOR_ATTRIBUTION_REGRESSION",
                                f"contributors[{handle}].{fld}",
                                f"Contributor {handle!r} {fld} dropped from {pv!r} to {nv!r}.",
                                prev=pv,
                                next_val=nv,
                            )
                        )

        # 9. optimiser_discovery lineage / confirmed records / discoveries continuity.
        prev_od = prev_snapshot.get("optimiser_discovery")
        next_od = next_snapshot.get("optimiser_discovery")
        if isinstance(prev_od, Mapping):
            next_od_map = next_od if isinstance(next_od, Mapping) else {}
            _check_id_set_monotonic(
                violations,
                prev_items=prev_od.get("confirmed_records"),
                next_items=next_od_map.get("confirmed_records"),
                id_keys=("evaluation_id", "optimiser_id", "id"),
                count_code="OPTIMISER_CONFIRMED_RECORDS_LOSS",
                loss_code="OPTIMISER_CONFIRMED_RECORDS_LOSS",
                field="optimiser_discovery.confirmed_records",
            )
            _check_id_set_monotonic(
                violations,
                prev_items=prev_od.get("discoveries"),
                next_items=next_od_map.get("discoveries"),
                id_keys=("evaluation_id", "optimiser_id", "id"),
                count_code="OPTIMISER_DISCOVERIES_LOSS",
                loss_code="OPTIMISER_DISCOVERIES_LOSS",
                field="optimiser_discovery.discoveries",
            )
            prev_inc = prev_od.get("confirmed_incumbents")
            next_inc = next_od_map.get("confirmed_incumbents")
            if isinstance(prev_inc, Mapping):
                next_inc_map = next_inc if isinstance(next_inc, Mapping) else {}
                missing_inc = sorted(set(prev_inc) - set(next_inc_map))
                if missing_inc or len(next_inc_map) < len(prev_inc):
                    violations.append(
                        _violation(
                            "OPTIMISER_CONFIRMED_INCUMBENTS_LOSS",
                            "optimiser_discovery.confirmed_incumbents",
                            f"Lost optimiser confirmed_incumbents: missing={missing_inc[:10]}.",
                            prev=len(prev_inc),
                            next_val=len(next_inc_map),
                        )
                    )
            prev_lin = prev_od.get("lineage")
            next_lin = next_od_map.get("lineage")
            if isinstance(prev_lin, Mapping):
                next_lin_map = next_lin if isinstance(next_lin, Mapping) else {}
                _check_id_set_monotonic(
                    violations,
                    prev_items=prev_lin.get("nodes"),
                    next_items=next_lin_map.get("nodes"),
                    id_keys=("id", "optimiser_id"),
                    count_code="OPTIMISER_LINEAGE_LOSS",
                    loss_code="OPTIMISER_LINEAGE_LOSS",
                    field="optimiser_discovery.lineage.nodes",
                )
                prev_edges = prev_lin.get("edges") if isinstance(prev_lin.get("edges"), list) else []
                next_edges = next_lin_map.get("edges") if isinstance(next_lin_map.get("edges"), list) else []
                if len(next_edges) < len(prev_edges):
                    violations.append(
                        _violation(
                            "OPTIMISER_LINEAGE_LOSS",
                            "optimiser_discovery.lineage.edges",
                            f"optimiser_discovery.lineage.edges dropped from {len(prev_edges)} to {len(next_edges)}.",
                            prev=len(prev_edges),
                            next_val=len(next_edges),
                        )
                    )
            elif isinstance(prev_lin, list):
                next_lin_list = next_lin if isinstance(next_lin, list) else []
                if len(next_lin_list) < len(prev_lin):
                    violations.append(
                        _violation(
                            "OPTIMISER_LINEAGE_LOSS",
                            "optimiser_discovery.lineage",
                            f"optimiser_discovery.lineage dropped from {len(prev_lin)} to {len(next_lin_list)}.",
                            prev=len(prev_lin),
                            next_val=len(next_lin_list),
                        )
                    )

        # 10. Transparency metadata monotonicity (tree_size & signature_status).
        prev_tr = prev_snapshot.get("transparency")
        next_tr = next_snapshot.get("transparency")
        if isinstance(prev_tr, Mapping):
            next_tr_map = next_tr if isinstance(next_tr, Mapping) else {}
            prev_ts = prev_tr.get("tree_size")
            next_ts = next_tr_map.get("tree_size")
            if isinstance(prev_ts, int) and not isinstance(prev_ts, bool):
                if not isinstance(next_ts, int) or isinstance(next_ts, bool) or next_ts < prev_ts:
                    violations.append(
                        _violation(
                            "TRANSPARENCY_TREE_SIZE_REGRESSION",
                            "transparency.tree_size",
                            f"Transparency tree_size regressed from {prev_ts!r} to {next_ts!r}.",
                            prev=prev_ts,
                            next_val=next_ts,
                        )
                    )
            prev_sig = prev_tr.get("signature_status")
            next_sig = next_tr_map.get("signature_status")
            prev_sig_norm = prev_sig.strip().lower() if isinstance(prev_sig, str) else ""
            next_sig_norm = next_sig.strip().lower() if isinstance(next_sig, str) else ""
            if prev_sig_norm == "signed_verified" and next_sig_norm != "signed_verified":
                violations.append(
                    _violation(
                        "TRANSPARENCY_SIGNATURE_DOWNGRADE",
                        "transparency.signature_status",
                        f"Transparency signature_status downgraded from {prev_sig!r} to {next_sig!r}.",
                        prev=prev_sig,
                        next_val=next_sig,
                    )
                )

    # Apply explicit auditable recovery override (never overrides fixture_mode!).
    overridden: list[dict[str, Any]] = []
    remaining: list[dict[str, Any]] = []
    if override_reason:
        accepted_overrides.append(f"allow_recovery_override:{override_reason}")
        for v in violations:
            if v["code"] in NON_OVERRIDABLE_CODES or v["code"] == "EMPTY_RECOVERY_OVERRIDE_REASON":
                remaining.append(v)
            else:
                overridden.append(v)
    else:
        remaining = violations

    # If --allow-moderation-unavailable covered moderation_last_scan_utc disappearing
    # while moderation_state was explicitly overridden, keep timestamp loss visible
    # unless recovery override is passed — do NOT silently suppress timestamp regression.
    return {
        "ok": len(remaining) == 0,
        "overridden": bool(overridden),
        "override_reason": override_reason,
        "accepted_overrides": accepted_overrides,
        "violation_codes": sorted({v["code"] for v in remaining}),
        "violations": remaining,
        "overridden_violations": overridden,
        "warnings": warnings,
        "transparency_audit": tr_audit,
        "has_prev_snapshot": prev_snapshot is not None,
    }


def _load_json_file(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path}")
    return data


def _load_json_git(spec: str, default_path: str = "snapshots/public/snapshot.json") -> dict[str, Any]:
    git_spec = spec if ":" in spec else f"{spec}:{default_path}"
    raw = subprocess.check_output(["git", "show", git_spec], stderr=subprocess.PIPE)
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in git ref {git_spec!r}")
    return data


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify hard publication integrity invariants between previous and candidate snapshots."
    )
    prev_grp = parser.add_mutually_exclusive_group()
    prev_grp.add_argument("--prev", type=Path, default=None, help="Path to previous authoritative snapshot.json.")
    prev_grp.add_argument(
        "--prev-git",
        default=None,
        help="Git ref or ref:path to previous authoritative snapshot.json.",
    )
    next_grp = parser.add_mutually_exclusive_group(required=True)
    next_grp.add_argument("--next", type=Path, default=None, help="Path to candidate snapshot.json.")
    next_grp.add_argument(
        "--next-git",
        default=None,
        help="Git ref or ref:path to candidate snapshot.json.",
    )
    parser.add_argument(
        "--allow-moderation-unavailable",
        action="store_true",
        help="Emergency flag allowing moderation_state fresh/loaded -> unavailable/None.",
    )
    parser.add_argument(
        "--allow-recovery-override",
        default=None,
        help="Explicit non-empty audit reason permitting emergency/correction/archival regressions (never overrides fixture_mode).",
    )
    parser.add_argument(
        "--max-timestamp-skew-seconds",
        type=int,
        default=0,
        help="Allowed backward timestamp skew in seconds (default: 0, strict non-regression).",
    )
    parser.add_argument(
        "--strict-transparency-coverage",
        action="store_true",
        help="Fail instead of warning when a populated ledger lacks transparency signature coverage.",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON report to stdout.")
    args = parser.parse_args(argv)

    prev_snap: dict[str, Any] | None = None
    if args.prev is not None:
        prev_snap = _load_json_file(args.prev)
    elif args.prev_git is not None:
        prev_snap = _load_json_git(args.prev_git)

    next_snap = _load_json_file(args.next) if args.next is not None else _load_json_git(args.next_git)

    report = evaluate_publication_invariants(
        prev_snap,
        next_snap,
        allow_moderation_unavailable=bool(args.allow_moderation_unavailable),
        allow_recovery_override=args.allow_recovery_override,
        max_timestamp_skew_seconds=int(args.max_timestamp_skew_seconds),
        strict_transparency_coverage=bool(args.strict_transparency_coverage),
    )

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        if report["overridden"]:
            status = "PASS (OVERRIDDEN)"
        print(f"publication_invariants: {status}")
        if report["override_reason"]:
            print(f"  override_reason: {report['override_reason']}")
        tr_audit = report["transparency_audit"]
        if tr_audit["signature_coverage_missing"]:
            print(f"  WARNING [TRANSPARENCY_SIGNATURE_COVERAGE_MISSING] {tr_audit['message']}")
        for w in report["warnings"]:
            if w["code"] != "TRANSPARENCY_SIGNATURE_COVERAGE_MISSING":
                print(f"  WARNING [{w['code']}] {w['field']}: {w['message']}")
        for v in report["overridden_violations"]:
            print(f"  OVERRIDDEN [{v['code']}] {v['field']}: {v['message']}")
        for v in report["violations"]:
            print(f"  ERROR [{v['code']}] {v['field']}: {v['message']}", file=sys.stderr)
        if report["violations"]:
            print(
                f"  violation_codes: {', '.join(report['violation_codes'])}",
                file=sys.stderr,
            )

    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
