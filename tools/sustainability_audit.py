#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Challenge sustainability & longevity audit (pure Python stdlib, read-only).

Reads the append-only event ledger (`--ledger PATH` or `--ledger-ref GIT_REF`),
`challenges/open_races.json`, `challenges/headroom_report.json`, and
`challenges/saturation_registry.json`, and classifies every open case strictly
into:
    unattempted | first_submission | active_improvement |
    search_plateau | verifier_limited | formally_optimal

Scientific invariants:
- Never equates failed numerical search or search plateaus with mathematical
  impossibility. Only `PROVEN_OPTIMAL` marks `formally_optimal`.
- Counts distinct principals strictly by numeric GitHub `owner_id` (shared
  accounts/bird aliases such as ALBATROSS and KESTREL under `39216971` count
  strictly as 1 owner, never as independent contributors).
- Matches events strictly on `(race_id, spec_version, case_id)`. Prior-version
  events are reported separately and never conflated with active successor specs.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
from pathlib import Path
import statistics
import subprocess
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_SATURATION_PATH = REPO_ROOT / "challenges" / "saturation_registry.json"

SCHEMA_VERSION = "rtz-sustainability-audit-v1"
CLASSIFICATIONS: tuple[str, ...] = (
    "unattempted",
    "first_submission",
    "active_improvement",
    "search_plateau",
    "verifier_limited",
    "formally_optimal",
)


def _parse_iso_utc(value: Any) -> datetime | None:
    if not isinstance(value, str) or not value.strip():
        return None
    raw = value.strip()
    if raw.endswith("Z"):
        raw = raw[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(raw)
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _parse_ledger_lines(text: str) -> list[dict[str, Any]]:
    events: list[dict[str, Any]] = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s:
            continue
        obj = json.loads(s)
        if isinstance(obj, dict):
            events.append(obj)
    return events


def load_ledger_events(
    *,
    ledger_path: Path | None = None,
    ledger_ref: str | None = None,
    repo_root: Path = REPO_ROOT,
) -> tuple[list[dict[str, Any]], str]:
    if ledger_path is not None and ledger_ref is not None:
        raise ValueError("Pass at most one of ledger_path or ledger_ref.")
    if ledger_ref is not None:
        spec = f"{ledger_ref}:events/ledger.jsonl"
        out = subprocess.check_output(
            ["git", "-C", str(repo_root), "show", spec],
            text=True,
            encoding="utf-8",
        )
        return _parse_ledger_lines(out), spec
    target = ledger_path if ledger_path is not None else (repo_root / "events" / "ledger.jsonl")
    if not target.is_file():
        return [], str(target)
    return _parse_ledger_lines(target.read_text(encoding="utf-8")), str(target)


def _median_or_none(values: Sequence[float]) -> float | None:
    if not values:
        return None
    return round(float(statistics.median(values)), 2)


def _mean_or_none(values: Sequence[float]) -> float | None:
    if not values:
        return None
    return round(float(statistics.mean(values)), 2)


def _gap_pct(high: float | int | None, low: float | int | None) -> float | None:
    if high is None or low is None:
        return None
    h = float(high)
    l = float(low)
    if h <= 0.0:
        return None
    return round(100.0 * (h - l) / h, 2)


def _normalize_owner_id(ev: Mapping[str, Any]) -> str | None:
    raw = ev.get("owner_id")
    if raw is None:
        raw = ev.get("github_owner_id")
    if isinstance(raw, bool) or raw is None:
        return None
    if isinstance(raw, int):
        return str(raw) if raw > 0 else None
    text = str(raw).strip()
    if text.isdigit() and int(text) > 0:
        return str(int(text))
    return None


def _extract_case_cost(ev: Mapping[str, Any], case_id: str) -> int | float | None:
    cc = ev.get("case_costs")
    if isinstance(cc, Mapping) and case_id in cc:
        val = cc[case_id]
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            return val
    wc = ev.get("work_cost")
    if isinstance(wc, (int, float)) and not isinstance(wc, bool):
        return wc
    return None


def _headroom_case_lookup(
    headroom_report: Mapping[str, Any] | None,
) -> dict[tuple[str, int, str], Mapping[str, Any]]:
    out: dict[tuple[str, int, str], Mapping[str, Any]] = {}
    if not isinstance(headroom_report, Mapping):
        return out
    by_race = headroom_report.get("by_race_id")
    if not isinstance(by_race, Mapping):
        return out
    for rid, rinfo in by_race.items():
        if not isinstance(rinfo, Mapping):
            continue
        sv = int(rinfo.get("spec_version") or 1)
        for c in rinfo.get("cases") or []:
            if isinstance(c, Mapping) and c.get("case_id"):
                out[(str(rid).upper(), sv, str(c["case_id"]))] = c
    return out


def _saturation_case_lookup(
    saturation_registry: Mapping[str, Any] | None,
) -> dict[tuple[str, int, str], Mapping[str, Any]]:
    out: dict[tuple[str, int, str], Mapping[str, Any]] = {}
    if not isinstance(saturation_registry, Mapping):
        return out
    cases = saturation_registry.get("cases")
    if isinstance(cases, Mapping):
        for c in cases.values():
            if isinstance(c, Mapping) and c.get("race_id") and c.get("case_id"):
                out[(str(c["race_id"]).upper(), int(c.get("spec_version") or 1), str(c["case_id"]))] = c
    elif isinstance(cases, list):
        for c in cases:
            if isinstance(c, Mapping) and c.get("race_id") and c.get("case_id"):
                out[(str(c["race_id"]).upper(), int(c.get("spec_version") or 1), str(c["case_id"]))] = c
    return out


def build_sustainability_audit(
    *,
    ledger_events: Sequence[Mapping[str, Any]],
    open_races_doc: Mapping[str, Any],
    headroom_report: Mapping[str, Any] | None = None,
    saturation_registry: Mapping[str, Any] | None = None,
    ledger_source: str = "events/ledger.jsonl",
    plateau_after_seconds: float | None = None,
    now_utc: datetime | None = None,
) -> dict[str, Any]:
    """Compute a deterministic challenge sustainability & velocity audit."""
    hr_map = _headroom_case_lookup(headroom_report)
    sat_map = _saturation_case_lookup(saturation_registry)

    registered_at: dict[tuple[str, int], datetime] = {}
    race_registered_count = 0
    plan_evaluated_events: list[Mapping[str, Any]] = []
    for ev in ledger_events:
        if ev.get("is_fixture") is True:
            continue
        etype = str(ev.get("type") or ev.get("event_type") or "")
        if etype == "race_registered":
            race_registered_count += 1
            rid = str(ev.get("race_id") or "").strip().upper()
            sv = int(ev.get("spec_version") or 1)
            dt = _parse_iso_utc(ev.get("recorded_at"))
            if rid and dt is not None:
                prev = registered_at.get((rid, sv))
                if prev is None or dt < prev:
                    registered_at[(rid, sv)] = dt
        elif etype == "plan_evaluated":
            if ev.get("proof_verified") is False:
                continue
            plan_evaluated_events.append(ev)

    # Index active open cases strictly by (race_id, spec_version, case_id).
    active_races = [
        r for r in (open_races_doc.get("races") or [])
        if isinstance(r, Mapping) and str(r.get("activation_status") or "open") == "open"
    ]
    active_case_keys: set[tuple[str, int, str]] = set()
    for r in active_races:
        rid = str(r.get("race_id") or "").strip().upper()
        sv = int(r.get("spec_version") or 1)
        for c in r.get("cases") or []:
            if isinstance(c, Mapping) and c.get("case_id"):
                active_case_keys.add((rid, sv, str(c["case_id"])))

    events_by_case: dict[tuple[str, int, str], list[Mapping[str, Any]]] = defaultdict(list)
    owner_event_counts: Counter[str] = Counter()
    authorship_counts: Counter[str] = Counter()
    archived_prior_version_events = 0
    unmatched_events = 0
    for ev in plan_evaluated_events:
        rid = str(ev.get("race_id") or "").strip().upper()
        sv = int(ev.get("spec_version") or 1)
        cid = str(ev.get("case_id") or "").strip()
        oid = _normalize_owner_id(ev)
        if oid is not None:
            owner_event_counts[oid] += 1
        am = str(ev.get("authorship_mode") or "unknown")
        authorship_counts[am] += 1

        key = (rid, sv, cid)
        if key in active_case_keys:
            events_by_case[key].append(ev)
        else:
            same_race_diff_ver = any(ar == rid and ac == cid and asv != sv for ar, asv, ac in active_case_keys)
            if same_race_diff_ver:
                archived_prior_version_events += 1
            else:
                unmatched_events += 1

    # Also track distinct race-level event coverage for context (matching live reports).
    evaluated_race_ids_all = sorted({str(ev.get("race_id") or "").upper() for ev in plan_evaluated_events if ev.get("race_id")})
    evaluated_case_keys_all = {
        (str(ev.get("race_id") or "").upper(), int(ev.get("spec_version") or 1), str(ev.get("case_id") or ""))
        for ev in plan_evaluated_events
        if ev.get("race_id") and ev.get("case_id")
    }

    case_rows: list[dict[str, Any]] = []
    all_ttfi: list[float] = []
    all_inter: list[float] = []
    global_class_counts: Counter[str] = Counter()
    family_buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
    family_race_ids: dict[str, set[str]] = defaultdict(set)

    for r in active_races:
        rid = str(r.get("race_id") or "").strip().upper()
        sv = int(r.get("spec_version") or 1)
        checker_family = str(r.get("checker_family") or "Unknown")
        alg_submode = str(r.get("alg_submode") or "")
        family_race_ids[checker_family].add(rid)

        for c in r.get("cases") or []:
            if not isinstance(c, Mapping) or not c.get("case_id"):
                continue
            cid = str(c["case_id"])
            key = (rid, sv, cid)
            hr_row = hr_map.get(key) or {}
            sat_row = sat_map.get(key) or {}

            headroom_status = str(hr_row.get("headroom_status") or c.get("headroom_status") or "HEADROOM_UNKNOWN")
            sat_flags = set(str(f) for f in (sat_row.get("status_flags") or []))
            baseline_cost = c.get("baseline_cost")
            reference_cost = c.get("reference_cost")
            lower_bound = hr_row.get("lower_bound", c.get("lower_bound"))
            difficulty_tier = sat_row.get("difficulty_tier")
            if difficulty_tier is None:
                difficulty_tier = r.get("difficulty_tier")

            evs = list(events_by_case.get(key, ()))
            # Sort deterministically by (recorded_at, event_id).
            evs.sort(
                key=lambda e: (
                    _parse_iso_utc(e.get("recorded_at")) or datetime.max.replace(tzinfo=timezone.utc),
                    str(e.get("event_id") or ""),
                )
            )

            verified_sub_count = len(evs)
            owner_ids = sorted({oid for e in evs if (oid := _normalize_owner_id(e)) is not None})
            case_auth_modes = Counter(str(e.get("authorship_mode") or "unknown") for e in evs)

            # Track strict improvement sequence starting from reference_cost (or baseline_cost if absent).
            incumbent: float | int | None = reference_cost if isinstance(reference_cost, (int, float)) else (
                baseline_cost if isinstance(baseline_cost, (int, float)) else None
            )
            imp_times: list[datetime] = []
            imp_costs: list[int | float] = []
            first_ev_dt: datetime | None = _parse_iso_utc(evs[0].get("recorded_at")) if evs else None
            last_ev_dt: datetime | None = _parse_iso_utc(evs[-1].get("recorded_at")) if evs else None

            for e in evs:
                cost = _extract_case_cost(e, cid)
                dt = _parse_iso_utc(e.get("recorded_at"))
                if cost is None:
                    continue
                if incumbent is None or cost < incumbent:
                    incumbent = cost
                    imp_costs.append(cost)
                    if dt is not None:
                        imp_times.append(dt)

            improvement_steps = len(imp_costs)
            reg_dt = registered_at.get((rid, sv))
            ttfi_seconds: float | None = None
            if imp_times:
                origin_dt = reg_dt if (reg_dt is not None and imp_times[0] >= reg_dt) else first_ev_dt
                if origin_dt is not None and imp_times[0] >= origin_dt:
                    ttfi_seconds = round((imp_times[0] - origin_dt).total_seconds(), 2)
                    all_ttfi.append(ttfi_seconds)

            inter_seconds: list[float] = []
            for t0, t1 in zip(imp_times, imp_times[1:]):
                delta = (t1 - t0).total_seconds()
                if delta >= 0:
                    inter_seconds.append(round(delta, 2))
                    all_inter.append(round(delta, 2))

            # Disjoint classification honoring formal-proof epistemic contract.
            is_plateau_time = False
            if (
                plateau_after_seconds is not None
                and now_utc is not None
                and verified_sub_count >= 1
                and last_ev_dt is not None
                and (now_utc - last_ev_dt).total_seconds() >= plateau_after_seconds
                and improvement_steps < 2
            ):
                is_plateau_time = True

            if headroom_status == "PROVEN_OPTIMAL":
                classification = "formally_optimal"
            elif headroom_status == "VERIFIER_LIMITED":
                classification = "verifier_limited"
            elif "SEARCH_PLATEAU" in sat_flags or is_plateau_time:
                classification = "search_plateau"
            elif improvement_steps >= 2:
                classification = "active_improvement"
            elif verified_sub_count >= 1:
                classification = "first_submission"
            else:
                classification = "unattempted"

            b_to_r = _gap_pct(baseline_cost, reference_cost)
            r_to_i = _gap_pct(reference_cost, incumbent)
            remaining_lb_gap = _gap_pct(incumbent, lower_bound) if isinstance(lower_bound, (int, float)) else None

            row = {
                "race_id": rid,
                "spec_version": sv,
                "case_id": cid,
                "checker_family": checker_family,
                "alg_submode": alg_submode,
                "difficulty_tier": difficulty_tier,
                "classification": classification,
                "headroom_status": headroom_status,
                "baseline_cost": baseline_cost,
                "reference_cost": reference_cost,
                "incumbent_cost": incumbent,
                "lower_bound": lower_bound,
                "baseline_to_ref_gap_pct": b_to_r,
                "ref_to_incumbent_gap_pct": r_to_i,
                "remaining_gap_to_lower_bound_pct": remaining_lb_gap,
                "verified_submission_count": verified_sub_count,
                "improvement_steps": improvement_steps,
                "distinct_owner_count": len(owner_ids),
                "owner_ids": owner_ids,
                "authorship_modes": dict(sorted(case_auth_modes.items())),
                "registered_at": reg_dt.strftime("%Y-%m-%dT%H:%M:%SZ") if reg_dt else None,
                "first_event_utc": first_ev_dt.strftime("%Y-%m-%dT%H:%M:%SZ") if first_ev_dt else None,
                "first_improvement_utc": imp_times[0].strftime("%Y-%m-%dT%H:%M:%SZ") if imp_times else None,
                "last_improvement_utc": imp_times[-1].strftime("%Y-%m-%dT%H:%M:%SZ") if imp_times else None,
                "time_to_first_improvement_seconds": ttfi_seconds,
                "inter_improvement_seconds": inter_seconds,
                "median_inter_improvement_seconds": _median_or_none(inter_seconds),
            }
            case_rows.append(row)
            global_class_counts[classification] += 1
            family_buckets[checker_family].append(row)

    # Aggregate per-family velocity & trivialization risk.
    per_family_velocity: dict[str, dict[str, Any]] = {}
    trivialized_families: list[dict[str, Any]] = []
    for fam in sorted(family_buckets):
        rows = family_buckets[fam]
        fam_cc = Counter(x["classification"] for x in rows)
        fam_subs = sum(x["verified_submission_count"] for x in rows)
        fam_imps = sum(x["improvement_steps"] for x in rows)
        fam_attempted = sum(1 for x in rows if x["verified_submission_count"] >= 1)
        fam_repeated = sum(1 for x in rows if x["improvement_steps"] >= 2)
        fam_multi_owner = sum(1 for x in rows if x["distinct_owner_count"] >= 2)
        fam_owners = sorted({oid for x in rows for oid in x["owner_ids"]})
        fam_inter = [d for x in rows for d in x["inter_improvement_seconds"]]
        fam_ttfi = [x["time_to_first_improvement_seconds"] for x in rows if x["time_to_first_improvement_seconds"] is not None]
        fam_b2r = [x["baseline_to_ref_gap_pct"] for x in rows if x["baseline_to_ref_gap_pct"] is not None]
        fam_r2i = [x["ref_to_incumbent_gap_pct"] for x in rows if x["ref_to_incumbent_gap_pct"] is not None]

        coverage_ratio = fam_attempted / len(rows) if rows else 0.0
        repeated_ratio = (fam_repeated / fam_attempted) if fam_attempted else 0.0
        avg_b2r = _mean_or_none(fam_b2r)
        avg_r2i = _mean_or_none(fam_r2i)

        risk_reasons: list[str] = []
        if fam_attempted >= 3 and coverage_ratio >= 0.5 and repeated_ratio < 0.25:
            risk_reasons.append("high_first_pass_coverage_low_follow_up")
        if avg_b2r is not None and avg_b2r <= 20.0:
            risk_reasons.append("shallow_baseline_to_reference_gap")
        if fam_attempted >= 3 and fam_imps == 0:
            risk_reasons.append("zero_strict_improvements_after_submissions")
        trivialization_risk = "high" if len(risk_reasons) >= 2 else ("moderate" if len(risk_reasons) == 1 else "low")
        if fam_attempted >= 3 and risk_reasons:
            trivialized_families.append(
                {
                    "checker_family": fam,
                    "trivialization_risk": trivialization_risk,
                    "reasons": risk_reasons,
                    "attempted_cases": fam_attempted,
                    "open_cases": len(rows),
                    "repeated_improvement_cases": fam_repeated,
                    "avg_baseline_to_ref_gap_pct": avg_b2r,
                    "avg_ref_to_incumbent_gap_pct": avg_r2i,
                }
            )

        per_family_velocity[fam] = {
            "open_races": len(family_race_ids[fam]),
            "open_cases": len(rows),
            "classification_counts": {k: fam_cc.get(k, 0) for k in CLASSIFICATIONS},
            "attempted_cases": fam_attempted,
            "verified_submissions": fam_subs,
            "improvement_steps": fam_imps,
            "repeated_improvement_cases": fam_repeated,
            "multi_owner_cases": fam_multi_owner,
            "distinct_owner_count": len(fam_owners),
            "owner_ids": fam_owners,
            "median_time_to_first_improvement_seconds": _median_or_none(fam_ttfi),
            "median_inter_improvement_seconds": _median_or_none(fam_inter),
            "avg_baseline_to_ref_gap_pct": avg_b2r,
            "avg_ref_to_incumbent_gap_pct": avg_r2i,
            "first_pass_coverage_ratio": round(coverage_ratio, 4),
            "repeated_improvement_ratio": round(repeated_ratio, 4),
            "trivialization_risk": trivialization_risk,
            "trivialization_reasons": risk_reasons,
        }

    repeated_cases = sum(1 for x in case_rows if x["improvement_steps"] >= 2)
    multi_owner_cases = sum(1 for x in case_rows if x["distinct_owner_count"] >= 2)
    matched_open_case_events = sum(x["verified_submission_count"] for x in case_rows)

    return {
        "schema_version": SCHEMA_VERSION,
        "ledger_source": ledger_source,
        "summary": {
            "ledger_events_total": len(ledger_events),
            "race_registered_count": race_registered_count,
            "plan_evaluated_count": len(plan_evaluated_events),
            "evaluated_race_count_all_versions": len(evaluated_race_ids_all),
            "evaluated_case_count_all_versions": len(evaluated_case_keys_all),
            "matched_open_case_events": matched_open_case_events,
            "archived_prior_version_events": archived_prior_version_events,
            "unmatched_events": unmatched_events,
            "total_open_races": len(active_races),
            "total_open_cases": len(case_rows),
            "classification_counts": {k: global_class_counts.get(k, 0) for k in CLASSIFICATIONS},
            "repeated_improvement_cases": repeated_cases,
            "multi_owner_cases": multi_owner_cases,
            "distinct_owner_count": len(owner_event_counts),
            "distinct_owner_ids": sorted(owner_event_counts),
            "owner_event_counts": dict(sorted(owner_event_counts.items())),
            "authorship_mode_counts": dict(sorted(authorship_counts.items())),
            "median_time_to_first_improvement_seconds": _median_or_none(all_ttfi),
            "median_inter_improvement_seconds": _median_or_none(all_inter),
            "inter_improvement_sample_count": len(all_inter),
        },
        "per_family_velocity": per_family_velocity,
        "trivialized_families": trivialized_families,
        "remaining_headroom": {
            "unattempted_cases": global_class_counts.get("unattempted", 0),
            "first_submission_cases": global_class_counts.get("first_submission", 0),
            "active_improvement_cases": global_class_counts.get("active_improvement", 0),
            "search_plateau_cases": global_class_counts.get("search_plateau", 0),
            "verifier_limited_cases": global_class_counts.get("verifier_limited", 0),
            "formally_optimal_cases": global_class_counts.get("formally_optimal", 0),
        },
        "non_independence_note": (
            "Distinct contributors are counted strictly by numeric GitHub owner_id. "
            "Shared bird aliases under the same operator (e.g. ALBATROSS and KESTREL "
            "under owner_id 39216971) always count as 1 owner, never independent principals."
        ),
        "epistemic_note": (
            "search_plateau, first_submission, and failed numerical search never imply "
            "mathematical impossibility or optimality. Only formally verified full-space "
            "Lean 4.14.0 lower-bound equality (PROVEN_OPTIMAL) marks formally_optimal."
        ),
        "cases": case_rows,
    }


def render_markdown_summary(report: Mapping[str, Any]) -> str:
    s = report["summary"]
    cc = s["classification_counts"]
    lines = [
        "# Challenge Sustainability Audit Summary",
        "",
        f"- Ledger source: `{report['ledger_source']}` ({s['ledger_events_total']} events: {s['race_registered_count']} `race_registered`, {s['plan_evaluated_count']} `plan_evaluated`)",
        f"- Active catalog: {s['total_open_races']} open races / {s['total_open_cases']} cases",
        f"- Classifications: `unattempted={cc['unattempted']}`, `first_submission={cc['first_submission']}`, `active_improvement={cc['active_improvement']}`, `search_plateau={cc['search_plateau']}`, `verifier_limited={cc['verifier_limited']}`, `formally_optimal={cc['formally_optimal']}`",
        f"- Repeated-improvement cases: {s['repeated_improvement_cases']} | Multi-owner cases: {s['multi_owner_cases']} | Distinct numeric owners: {s['distinct_owner_count']} ({s['owner_event_counts']})",
        f"- Authorship modes: {s['authorship_mode_counts']}",
        f"- Median time-to-first-improvement: {s['median_time_to_first_improvement_seconds']}s | Median inter-improvement: {s['median_inter_improvement_seconds']}s ({s['inter_improvement_sample_count']} intervals)",
        "",
        "## Per-Family Velocity",
        "",
        "| Checker Family | Open Cases | Attempted | Subs | Imp Steps | Repeated | Multi-Owner | Owners | Med Inter (s) | B->R Gap % | R->I Gap % | Risk |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for fam, info in report["per_family_velocity"].items():
        lines.append(
            f"| `{fam}` | {info['open_cases']} | {info['attempted_cases']} | {info['verified_submissions']} | "
            f"{info['improvement_steps']} | {info['repeated_improvement_cases']} | {info['multi_owner_cases']} | "
            f"{info['distinct_owner_count']} | {info['median_inter_improvement_seconds']} | "
            f"{info['avg_baseline_to_ref_gap_pct']} | {info['avg_ref_to_incumbent_gap_pct']} | {info['trivialization_risk']} |"
        )
    lines.extend(["", f"> {report['non_independence_note']}", "", f"> {report['epistemic_note']}", ""])
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read-only sustainability & longevity audit over the Race to Zero event ledger."
    )
    parser.add_argument("--ledger", type=Path, default=None, help="Path to events/ledger.jsonl.")
    parser.add_argument("--ledger-ref", type=str, default=None, help="Git ref (e.g. origin/competition-data).")
    parser.add_argument("--open-races", type=Path, default=DEFAULT_OPEN_RACES_PATH)
    parser.add_argument("--headroom", type=Path, default=DEFAULT_HEADROOM_PATH)
    parser.add_argument("--saturation", type=Path, default=DEFAULT_SATURATION_PATH)
    parser.add_argument("--plateau-after-seconds", type=float, default=None)
    parser.add_argument("--json", action="store_true", help="Emit JSON report to stdout.")
    parser.add_argument("--json-out", type=Path, default=None, help="Write JSON report to file.")
    parser.add_argument("--md-out", type=Path, default=None, help="Write Markdown summary to file.")
    args = parser.parse_args(argv)

    events, src = load_ledger_events(ledger_path=args.ledger, ledger_ref=args.ledger_ref)
    open_races_doc = json.loads(args.open_races.read_text(encoding="utf-8"))
    headroom_doc = json.loads(args.headroom.read_text(encoding="utf-8")) if args.headroom.is_file() else None
    sat_doc = json.loads(args.saturation.read_text(encoding="utf-8")) if args.saturation.is_file() else None

    report = build_sustainability_audit(
        ledger_events=events,
        open_races_doc=open_races_doc,
        headroom_report=headroom_doc,
        saturation_registry=sat_doc,
        ledger_source=src,
        plateau_after_seconds=args.plateau_after_seconds,
        now_utc=datetime.now(timezone.utc),
    )

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(render_markdown_summary(report), encoding="utf-8")

    if args.json or (args.json_out is None and args.md_out is None):
        print(json.dumps(report, indent=2))
    else:
        print(render_markdown_summary(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
