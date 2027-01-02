# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic, rotating, family-diverse assignment recommendations.

Single source of truth for eliminating static single-family concentration across
`snapshot.json`, `/agent.txt`, CLI (`tools/rtz_cli.py`), and MCP (`rtz_mcp`).

Properties:
- Pure Python stdlib, 100% deterministic, zero randomness.
- Hourly deterministic rotation derived solely from `generated_at` (with a
  stable SHA-256 fallback if unparseable).
- Strict family diversity via epoch-rotated round-robin across `checker_family`,
  ensuring every eligible family is represented before any single family repeats.
- Preserves missing attempt telemetry as `None` / `"unknown"` (never coerced to 0)
  and NEVER equates inactivity, plateaus, or record coverage with `PROVEN_OPTIMAL`.
"""

from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import math
import re
from typing import Any, Callable, Mapping, Sequence

DIVERSE_ASSIGNMENTS_SCHEMA_VERSION = "rtz-diverse-assignments-v1"

COHORT_NAMES: tuple[str, ...] = (
    "first_record_opportunities",
    "record_improvements",
    "frontier_research",
    "optimality_and_lower_bounds",
)

_EXCLUDED_HEADROOM: frozenset[str] = frozenset({"PROVEN_OPTIMAL", "VERIFIER_LIMITED"})
_EXCLUDED_SATURATION: frozenset[str] = frozenset({"PROVEN_OPTIMAL", "VERIFIER_LIMITED"})
_EXCLUDED_LIFECYCLE: frozenset[str] = frozenset({"optimal", "closed", "quarantined", "retired"})
_EXCLUDED_SEARCH_SPACE: frozenset[str] = frozenset(
    {"formally_optimal", "globally_optimal", "verifier_limited", "closed"}
)
_OPTIMALITY_SATURATION_STATES: frozenset[str] = frozenset(
    {"SEARCH_PLATEAU", "LOWER_BOUND_PENDING", "COMPUTATIONALLY_EXHAUSTED"}
)

_TIER_RE = re.compile(r"tier\s*(\d+)", re.IGNORECASE)
_DIFFICULTY_TO_TIER: dict[str, int] = {
    "INTRODUCTORY": 1,
    "INTERMEDIATE": 2,
    "ADVANCED": 3,
    "EXPERT": 4,
    "FRONTIER": 5,
    "OPEN_RESEARCH": 5,
    "OPEN RESEARCH": 5,
}


def compute_rotation_epoch(generated_at: str | None) -> int:
    """Return deterministic hourly epoch for UTC ISO-8601 timestamp (SHA-256 fallback)."""
    raw = str(generated_at or "").strip()
    if raw:
        iso = raw[:-1] + "+00:00" if raw.endswith("Z") else raw
        try:
            dt = datetime.fromisoformat(iso)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            else:
                dt = dt.astimezone(timezone.utc)
            return int(dt.timestamp() // 3600)
        except ValueError:
            pass
    digest = hashlib.sha256(raw.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big") % (2**31)


def parse_difficulty_tier(value: Any, difficulty_label: Any = None) -> int | None:
    """Normalize numeric or textual difficulty tier into an int (1..5) or None."""
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    if isinstance(value, str):
        text = value.strip()
        if text:
            m = _TIER_RE.search(text)
            if m:
                return int(m.group(1))
            if text.isdigit():
                return int(text)
            upper = text.upper().replace("-", "_")
            if upper in _DIFFICULTY_TO_TIER:
                return _DIFFICULTY_TO_TIER[upper]
    if isinstance(difficulty_label, str):
        upper = difficulty_label.strip().upper().replace("-", "_")
        if upper in _DIFFICULTY_TO_TIER:
            return _DIFFICULTY_TO_TIER[upper]
    return None


def _opt_int(val: Any) -> int | None:
    if isinstance(val, int) and not isinstance(val, bool):
        return val
    return None


def _opt_float(val: Any) -> float | None:
    if isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val)):
        return float(val)
    return None


def _task_family(task: Mapping[str, Any], family_key: str = "checker_family") -> str:
    val = task.get(family_key)
    if isinstance(val, str) and val.strip() and val.strip().lower() != "unknown":
        return val.strip()
    fallback = task.get("checker_family") or task.get("family") or "unknown"
    text = str(fallback).strip()
    return text if text else "unknown"


def _task_key(task: Mapping[str, Any]) -> tuple[str, str]:
    rid = str(task.get("race_id") or "").strip()
    cid = str(task.get("case_id") or task.get("task_id") or rid).strip()
    return (rid, cid)


def _is_eligible_task(task: Mapping[str, Any]) -> bool:
    if not isinstance(task, Mapping):
        return False
    if task.get("bot_eligible") is False:
        return False
    if task.get("revoked") is True or task.get("is_tutorial") is True:
        return False
    status = str(task.get("status") or "open").strip().lower()
    if status != "open":
        return False
    lifecycle = str(task.get("lifecycle_state") or "open").strip().lower()
    if lifecycle in _EXCLUDED_LIFECYCLE:
        return False
    hr = str(task.get("headroom_status") or "").strip().upper()
    if hr in _EXCLUDED_HEADROOM:
        return False
    sat = str(task.get("saturation_state") or "").strip().upper()
    if sat in _EXCLUDED_SATURATION:
        return False
    ss = str(task.get("search_space_status") or "").strip().lower()
    if ss in _EXCLUDED_SEARCH_SPACE:
        return False
    rid = str(task.get("race_id") or "").strip()
    if not rid or rid.startswith("demo-"):
        return False
    return True


def _rotate_list(items: list[Any], shift: int) -> list[Any]:
    n = len(items)
    if n <= 1:
        return list(items)
    s = shift % n
    if s == 0:
        return list(items)
    return items[s:] + items[:s]


def _rotate_within_bands(
    items: list[Any],
    *,
    band_fn: Callable[[Any], Any],
    tie_fn: Callable[[Any], Any],
    shift: int,
) -> list[Any]:
    """Sort by (band, tie), then deterministically rotate inside each equal-band group."""
    if len(items) <= 1:
        return list(items)
    grouped: dict[Any, list[Any]] = {}
    for item in items:
        grouped.setdefault(band_fn(item), []).append(item)
    ordered: list[Any] = []
    for band in sorted(grouped):
        bucket = sorted(grouped[band], key=tie_fn)
        ordered.extend(_rotate_list(bucket, shift))
    return ordered


def interleave_by_family(
    items: Sequence[Mapping[str, Any]],
    *,
    generated_at: str | None,
    family_key: str = "checker_family",
    epoch_offset: int = 0,
    family_band_fn: Callable[[str], Any] | None = None,
    item_band_fn: Callable[[Mapping[str, Any]], Any] | None = None,
    item_tie_fn: Callable[[Mapping[str, Any]], Any] | None = None,
    limit: int | None = None,
) -> list[dict[str, Any]]:
    """Deterministic epoch-rotated round-robin interleaving across families.

    Every distinct family appears once before any family appears a second time.
    """
    if not items:
        return []
    epoch = compute_rotation_epoch(generated_at) + int(epoch_offset)
    by_family: dict[str, list[dict[str, Any]]] = {}
    for item in items:
        fam = _task_family(item, family_key=family_key)
        by_family.setdefault(fam, []).append(dict(item))

    default_tie = item_tie_fn or (
        lambda x: (str(x.get("race_id") or ""), str(x.get("case_id") or x.get("task_id") or ""))
    )
    for fam, bucket in list(by_family.items()):
        if item_band_fn is not None:
            by_family[fam] = _rotate_within_bands(
                bucket, band_fn=item_band_fn, tie_fn=default_tie, shift=epoch
            )
        else:
            by_family[fam] = _rotate_list(sorted(bucket, key=default_tie), epoch)

    fams = sorted(by_family.keys())
    if family_band_fn is not None:
        fam_order = _rotate_within_bands(fams, band_fn=family_band_fn, tie_fn=lambda f: f, shift=epoch)
    else:
        fam_order = _rotate_list(fams, epoch)

    out: list[dict[str, Any]] = []
    round_idx = 0
    while True:
        added = False
        for fam in fam_order:
            bucket = by_family[fam]
            if round_idx < len(bucket):
                out.append(bucket[round_idx])
                added = True
                if limit is not None and len(out) >= limit:
                    return out
        if not added:
            break
        round_idx += 1
    return out


def _format_recommendation(
    task: Mapping[str, Any],
    *,
    cohort: str,
    reason: str,
    recommended_mode: str | None = None,
) -> dict[str, Any]:
    prior_attempts = _opt_int(task.get("prior_unsuccessful_attempts"))
    recent_activity = _opt_int(task.get("recent_activity_count"))
    attempt_telemetry = "unknown" if prior_attempts is None else "observed"

    hr = str(task.get("headroom_status") or "HEADROOM_UNKNOWN").strip().upper()
    if hr in _EXCLUDED_HEADROOM:
        hr = "HEADROOM_UNKNOWN"
    sat = str(task.get("saturation_state") or "UNEXPLORED").strip().upper()
    if sat in _EXCLUDED_SATURATION:
        sat = "LOWER_BOUND_PENDING"

    diff_tier = parse_difficulty_tier(task.get("difficulty_tier"), task.get("difficulty"))
    uniq_disc = _opt_int(task.get("unique_verified_discoveries"))
    if uniq_disc is None:
        uniq_disc = _opt_int(task.get("exploration_count")) or 0

    entry: dict[str, Any] = {
        "task_id": str(task.get("task_id") or f"{task.get('case_id') or task.get('race_id')}-v{task.get('spec_version') or 1}"),
        "race_id": str(task.get("race_id") or ""),
        "case_id": str(task.get("case_id") or task.get("race_id") or ""),
        "spec_version": _opt_int(task.get("spec_version")) or 1,
        "checker_family": _task_family(task),
        "family": str(task.get("family") or _task_family(task)),
        "domain": str(task.get("domain") or "General computing"),
        "headroom_status": hr,
        "saturation_state": sat,
        "difficulty_tier": diff_tier,
        "unique_verified_discoveries": uniq_disc,
        "baseline_cost": _opt_int(task.get("baseline_cost")),
        "incumbent_cost": _opt_int(task.get("incumbent_cost")),
        "verified_lower_bound": _opt_int(task.get("verified_lower_bound")),
        "remaining_provable_gap": _opt_int(task.get("remaining_provable_gap")),
        "optimality_gap_pct": _opt_float(task.get("optimality_gap_pct")),
        "prior_unsuccessful_attempts": prior_attempts,
        "recent_activity_count": recent_activity,
        "attempt_telemetry": attempt_telemetry,
        "cohort": cohort,
        "reason": reason,
    }
    if recommended_mode is not None:
        entry["recommended_mode"] = recommended_mode
        entry["formal_optimality_claimed"] = False
    return entry


def enrich_tasks_from_open_races(
    tasks: Sequence[Mapping[str, Any]],
    open_races: Sequence[Mapping[str, Any]] | None,
) -> list[dict[str, Any]]:
    """Backfill `checker_family` and `difficulty_tier` on legacy task_index entries from open_races."""
    race_cf: dict[str, str] = {}
    race_dt: dict[str, int | None] = {}
    case_dt: dict[tuple[str, str], int | None] = {}
    for r in open_races or ():
        if not isinstance(r, Mapping):
            continue
        rid = str(r.get("id") or r.get("race_id") or "").strip()
        if not rid:
            continue
        cf = r.get("checker_family")
        if isinstance(cf, str) and cf.strip():
            race_cf[rid] = cf.strip()
        rdt = parse_difficulty_tier(r.get("difficulty_tier"), r.get("difficulty"))
        if rdt is not None:
            race_dt[rid] = rdt
        for c in r.get("cases") or ():
            if isinstance(c, Mapping) and c.get("case_id"):
                cdt = parse_difficulty_tier(c.get("difficulty_tier"), c.get("difficulty") or r.get("difficulty"))
                if cdt is not None:
                    case_dt[(rid, str(c["case_id"]))] = cdt

    enriched: list[dict[str, Any]] = []
    for t in tasks:
        if not isinstance(t, Mapping):
            continue
        item = dict(t)
        rid = str(item.get("race_id") or "").strip()
        cid = str(item.get("case_id") or "").strip()
        if not item.get("checker_family") and rid in race_cf:
            item["checker_family"] = race_cf[rid]
        if item.get("difficulty_tier") is None:
            dt = case_dt.get((rid, cid)) if cid else None
            if dt is None:
                dt = race_dt.get(rid)
            if dt is not None:
                item["difficulty_tier"] = dt
        enriched.append(item)
    return enriched


def build_diverse_recommendations(
    tasks: Sequence[Mapping[str, Any]],
    *,
    generated_at: str,
    recent_release_families: set[str] | frozenset[str] | Sequence[str] | None = None,
    cohort_size: int = 12,
    rotation_size: int = 24,
) -> dict[str, Any]:
    """Build deterministic, epoch-rotated, family-diverse cohort recommendations."""
    epoch = compute_rotation_epoch(generated_at)
    recent_set = {str(f).strip() for f in (recent_release_families or ()) if str(f).strip()}
    eff_cohort_size = max(1, int(cohort_size))
    eff_rotation_size = max(1, int(rotation_size))

    eligible: list[dict[str, Any]] = [dict(t) for t in tasks if _is_eligible_task(t)]

    # Per-family aggregate stats for coverage-aware prioritization.
    fam_total: dict[str, int] = {}
    fam_verified: dict[str, int] = {}
    for t in eligible:
        cf = _task_family(t)
        fam_total[cf] = fam_total.get(cf, 0) + 1
        disc = _opt_int(t.get("unique_verified_discoveries"))
        if disc is None:
            disc = _opt_int(t.get("exploration_count")) or 0
        if disc > 0:
            fam_verified[cf] = fam_verified.get(cf, 0) + 1

    fam_coverage_ratio: dict[str, float] = {
        cf: (fam_verified.get(cf, 0) / max(1, cnt)) for cf, cnt in fam_total.items()
    }

    search_eligible = [
        t for t in eligible if str(t.get("saturation_state") or "").upper() != "COMPUTATIONALLY_EXHAUSTED"
    ]

    # Cohort 1: first_record_opportunities (unique_verified_discoveries == 0).
    c1_pool = [
        t
        for t in search_eligible
        if (_opt_int(t.get("unique_verified_discoveries")) if t.get("unique_verified_discoveries") is not None else (_opt_int(t.get("exploration_count")) or 0)) == 0
    ]

    def _c1_fam_band(fam: str) -> tuple[int, int]:
        is_recent = 0 if fam in recent_set else 1
        cov = fam_coverage_ratio.get(fam, 1.0)
        cov_band = 0 if cov == 0.0 else (1 if cov < 0.5 else 2)
        return (is_recent, cov_band)

    def _c1_item_band(t: Mapping[str, Any]) -> tuple[int, int]:
        hr = str(t.get("headroom_status") or "HEADROOM_UNKNOWN").upper()
        hr_rank = 0 if hr == "HEADROOM_DEMONSTRATED" else (1 if hr == "HEADROOM_UNKNOWN" else 2)
        pend = _opt_int(t.get("outstanding_verifications"))
        pend_rank = 0 if (pend is None or pend == 0) else 1
        return (hr_rank, pend_rank)

    c1_ordered = interleave_by_family(
        c1_pool,
        generated_at=generated_at,
        epoch_offset=0,
        family_band_fn=_c1_fam_band,
        item_band_fn=_c1_item_band,
        limit=eff_cohort_size,
    )
    first_record_opportunities = [
        _format_recommendation(
            t,
            cohort="first_record_opportunities",
            reason=(
                "newly_released_zero_record_family"
                if _task_family(t) in recent_set or fam_coverage_ratio.get(_task_family(t), 1.0) == 0.0
                else "zero_verified_discoveries_open_case"
            ),
        )
        for t in c1_ordered
    ]

    # Cohort 2: record_improvements (unique_verified_discoveries > 0 with active headroom).
    def _has_active_headroom(t: Mapping[str, Any]) -> bool:
        hr = str(t.get("headroom_status") or "").upper()
        rem = _opt_int(t.get("remaining_provable_gap"))
        return hr == "HEADROOM_DEMONSTRATED" or rem is None or rem > 0

    c2_pool = [
        t
        for t in search_eligible
        if (_opt_int(t.get("unique_verified_discoveries")) or 0) > 0
        and _has_active_headroom(t)
        and str(t.get("saturation_state") or "").upper() not in _OPTIMALITY_SATURATION_STATES
    ]
    if not c2_pool:
        c2_pool = [
            t
            for t in search_eligible
            if (_opt_int(t.get("unique_verified_discoveries")) or 0) > 0 and _has_active_headroom(t)
        ]

    def _c2_item_band(t: Mapping[str, Any]) -> tuple[int, int]:
        hr = str(t.get("headroom_status") or "").upper()
        hr_rank = 0 if hr == "HEADROOM_DEMONSTRATED" else 1
        rel = _opt_float(t.get("relative_improvement_pct"))
        mag_band = 0 if (rel is not None and rel >= 15.0) else (1 if (rel is not None and rel > 0.0) else 2)
        return (hr_rank, mag_band)

    c2_ordered = interleave_by_family(
        c2_pool,
        generated_at=generated_at,
        epoch_offset=1,
        item_band_fn=_c2_item_band,
        limit=eff_cohort_size,
    )
    record_improvements = [
        _format_recommendation(
            t,
            cohort="record_improvements",
            reason="active_headroom_with_verified_records",
        )
        for t in c2_ordered
    ]

    # Cohort 3: frontier_research (difficulty_tier >= 3 or highest available per family, balanced across ALL families).
    c3_pool: list[dict[str, Any]] = []
    fams_with_tier3: set[str] = set()
    by_cf_search: dict[str, list[dict[str, Any]]] = {}
    for t in search_eligible:
        by_cf_search.setdefault(_task_family(t), []).append(t)

    for cf, bucket in sorted(by_cf_search.items()):
        tiered = [(parse_difficulty_tier(t.get("difficulty_tier"), t.get("difficulty")), t) for t in bucket]
        hard = [t for tier, t in tiered if tier is not None and tier >= 3]
        if hard:
            fams_with_tier3.add(cf)
            c3_pool.extend(hard)
        else:
            known_tiers = [tier for tier, _ in tiered if tier is not None]
            if known_tiers:
                max_t = max(known_tiers)
                c3_pool.extend(t for tier, t in tiered if tier == max_t)
            else:
                # Family lacks difficulty_tier metadata; select highest baseline-cost open cases.
                ranked_cost = sorted(
                    bucket,
                    key=lambda x: (-(_opt_int(x.get("baseline_cost")) or 0), _task_key(x)),
                )
                c3_pool.extend(ranked_cost[: max(2, len(ranked_cost) // 4)])

    def _c3_fam_band(fam: str) -> int:
        return 0 if fam in fams_with_tier3 else 1

    def _c3_item_band(t: Mapping[str, Any]) -> int:
        tier = parse_difficulty_tier(t.get("difficulty_tier"), t.get("difficulty"))
        return -(tier or 0)

    c3_ordered = interleave_by_family(
        c3_pool,
        generated_at=generated_at,
        epoch_offset=2,
        family_band_fn=_c3_fam_band,
        item_band_fn=_c3_item_band,
        limit=eff_cohort_size,
    )
    frontier_research = [
        _format_recommendation(
            t,
            cohort="frontier_research",
            reason=(
                "frontier_tier_ge_3"
                if (parse_difficulty_tier(t.get("difficulty_tier"), t.get("difficulty")) or 0) >= 3
                else "family_highest_available_tier"
            ),
        )
        for t in c3_ordered
    ]

    # Cohort 4: optimality_and_lower_bounds (plateaued / LOWER_BOUND_PENDING / near-bound open cases).
    def _is_optimality_candidate(t: Mapping[str, Any]) -> bool:
        sat = str(t.get("saturation_state") or "").upper()
        if sat in _OPTIMALITY_SATURATION_STATES:
            return True
        rem = _opt_int(t.get("remaining_provable_gap"))
        if rem is not None and rem > 0:
            return True
        days = _opt_float(t.get("days_since_improvement"))
        if days is not None and days >= 7.0:
            return True
        hr = str(t.get("headroom_status") or "").upper()
        if hr == "POTENTIALLY_VERIFIER_LIMITED":
            return True
        return False

    c4_pool = [t for t in eligible if _is_optimality_candidate(t)]

    def _c4_item_band(t: Mapping[str, Any]) -> tuple[int, int]:
        sat = str(t.get("saturation_state") or "").upper()
        rem = _opt_int(t.get("remaining_provable_gap"))
        gap_pct = _opt_float(t.get("optimality_gap_pct"))
        if sat == "COMPUTATIONALLY_EXHAUSTED" or (rem is not None and rem <= 2):
            return (0, rem if rem is not None else 0)
        if sat == "LOWER_BOUND_PENDING" or (gap_pct is not None and gap_pct <= 25.0):
            return (1, int(gap_pct) if gap_pct is not None else 50)
        if sat == "SEARCH_PLATEAU":
            return (2, 0)
        return (3, 0)

    c4_ordered = interleave_by_family(
        c4_pool,
        generated_at=generated_at,
        epoch_offset=3,
        item_band_fn=_c4_item_band,
        limit=eff_cohort_size,
    )
    optimality_and_lower_bounds: list[dict[str, Any]] = []
    for t in c4_ordered:
        sat = str(t.get("saturation_state") or "").upper()
        rem = _opt_int(t.get("remaining_provable_gap"))
        mode = (
            "optimality_certification"
            if (sat == "COMPUTATIONALLY_EXHAUSTED" or (rem is not None and rem <= 2))
            else "lower_bound_discovery"
        )
        optimality_and_lower_bounds.append(
            _format_recommendation(
                t,
                cohort="optimality_and_lower_bounds",
                reason="plateau_or_near_bound_lower_bound_target",
                recommended_mode=mode,
            )
        )

    cohorts: dict[str, list[dict[str, Any]]] = {
        "first_record_opportunities": first_record_opportunities,
        "record_improvements": record_improvements,
        "frontier_research": frontier_research,
        "optimality_and_lower_bounds": optimality_and_lower_bounds,
    }

    # Build balanced_rotation interleaving all 4 cohorts with strict family-diversity cap
    # and zero adjacent same-family entries whenever >= 2 families are eligible.
    fallback_items = [
        _format_recommendation(
            t,
            cohort=(
                "first_record_opportunities"
                if (_opt_int(t.get("unique_verified_discoveries")) or 0) == 0
                else "frontier_research"
            ),
            reason="family_coverage_balance",
        )
        for t in interleave_by_family(
            search_eligible or eligible,
            generated_at=generated_at,
            epoch_offset=0,
            family_band_fn=_c1_fam_band,
        )
    ]

    candidate_queues: dict[str, list[dict[str, Any]]] = {
        name: list(cohorts[name]) for name in COHORT_NAMES
    }
    candidate_queues["_fallback"] = fallback_items

    present_families = sorted(fam_total.keys())
    num_present_families = len(present_families)
    per_family_cap = (
        eff_rotation_size
        if num_present_families <= 1
        else max(1, math.ceil(eff_rotation_size / num_present_families))
    )

    balanced_rotation: list[dict[str, Any]] = []
    used_keys: set[tuple[str, str]] = set()
    rot_fam_counts: dict[str, int] = {}
    prev_family: str | None = None
    cohort_cursor = 0

    def _remaining_eligible_candidates() -> list[tuple[str, int, dict[str, Any]]]:
        """Collect unused candidates respecting per_family_cap."""
        avail: list[tuple[str, int, dict[str, Any]]] = []
        ordered_queues = [
            COHORT_NAMES[(cohort_cursor + offset) % len(COHORT_NAMES)]
            for offset in range(len(COHORT_NAMES))
        ] + ["_fallback"]
        for qname in ordered_queues:
            for idx, item in enumerate(candidate_queues[qname]):
                key = _task_key(item)
                if key in used_keys:
                    continue
                cf = item["checker_family"]
                if rot_fam_counts.get(cf, 0) >= per_family_cap:
                    continue
                avail.append((qname, idx, item))
        return avail

    while len(balanced_rotation) < eff_rotation_size:
        avail = _remaining_eligible_candidates()
        if not avail:
            break

        # Enforce strict no-adjacent same-family rule whenever >= 2 families exist.
        if num_present_families >= 2 and prev_family is not None:
            non_adj = [row for row in avail if row[2]["checker_family"] != prev_family]
            if not non_adj:
                break
            pool_now = non_adj
        else:
            pool_now = avail

        # Ensure every eligible family is represented before any family repeats.
        min_fam_count = min(rot_fam_counts.get(row[2]["checker_family"], 0) for row in pool_now)
        best_tier = [
            row for row in pool_now if rot_fam_counts.get(row[2]["checker_family"], 0) == min_fam_count
        ]

        # Prioritize newly released families on their very first appearance.
        if min_fam_count == 0 and recent_set:
            recent_first = [row for row in best_tier if row[2]["checker_family"] in recent_set]
            if recent_first:
                best_tier = recent_first

        # Pick the first matching item in the current cohort round-robin order.
        chosen_q, _, chosen_item = best_tier[0]
        used_keys.add(_task_key(chosen_item))
        cf = chosen_item["checker_family"]
        rot_fam_counts[cf] = rot_fam_counts.get(cf, 0) + 1
        prev_family = cf
        balanced_rotation.append(dict(chosen_item))
        if chosen_q in COHORT_NAMES:
            cohort_cursor = (COHORT_NAMES.index(chosen_q) + 1) % len(COHORT_NAMES)
        else:
            cohort_cursor = (cohort_cursor + 1) % len(COHORT_NAMES)

    family_coverage = {
        "total_eligible_cases": len(eligible),
        "total_eligible_families": num_present_families,
        "distinct_families_in_rotation": len(rot_fam_counts),
        "max_per_family": max(rot_fam_counts.values(), default=0),
        "per_family_cap": per_family_cap,
        "rotation_family_counts": dict(sorted(rot_fam_counts.items())),
        "eligible_family_counts": dict(sorted(fam_total.items())),
        "attempt_telemetry_policy": "missing_treated_as_unknown",
        "inactivity_is_never_formal_optimality": True,
    }

    return {
        "schema_version": DIVERSE_ASSIGNMENTS_SCHEMA_VERSION,
        "generated_at": str(generated_at or ""),
        "rotation_epoch": epoch,
        "first_record_opportunities": first_record_opportunities,
        "record_improvements": record_improvements,
        "frontier_research": frontier_research,
        "optimality_and_lower_bounds": optimality_and_lower_bounds,
        "balanced_rotation": balanced_rotation,
        "family_coverage": family_coverage,
    }
