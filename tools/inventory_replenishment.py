#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Continuous inventory & replenishment assessment from authoritative data.

Computes honest saturation, headroom, reserve, and runway metrics from
``challenges/open_races.json``, ``challenges/headroom_report.json``, and an
optional ledger JSONL (e.g. from ``origin/competition-data:events/ledger.jsonl``).

Missing telemetry is always reported as ``None`` (serialized as ``null``),
never fabricated as ``0``.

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
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
GEN2_BACKLOG_PATH = REPO_ROOT / "challenges" / "ml_frontier_gen2_backlog.json"
GEN3_PORTFOLIO_PATH = REPO_ROOT / "challenges" / "ml_frontier_gen3_portfolio.json"

DEFAULT_TRIGGERS = {
    "min_fresh_ml_cases": 50,
    "min_reserve_families": 15,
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


def _load_ledger_from_git(ref: str, rel_path: str = "events/ledger.jsonl") -> list[dict[str, Any]]:
    raw = subprocess.check_output(["git", "show", f"{ref}:{rel_path}"], cwd=REPO_ROOT, text=True)
    return [json.loads(line) for line in raw.splitlines() if line.strip()]


def _load_ledger_from_file(path: Path) -> list[dict[str, Any]]:
    raw = path.read_text(encoding="utf-8")
    return [json.loads(line) for line in raw.splitlines() if line.strip()]


def compute_inventory_report(
    open_doc: dict[str, Any],
    *,
    headroom_doc: dict[str, Any] | None = None,
    ledger_events: list[dict[str, Any]] | None = None,
    reserve_families: int | None = None,
    now_utc: datetime | None = None,
    recent_hours: float = 24.0,
    triggers: dict[str, Any] | None = None,
) -> dict[str, Any]:
    trig = {**DEFAULT_TRIGGERS, **(triggers or {})}
    now = now_utc or datetime.now(timezone.utc)

    races = open_doc.get("races") or []
    cases_by_id: dict[str, dict[str, Any]] = {}
    assignable_ids: set[str] = set()
    ml_assignable_ids: set[str] = set()
    exhausted_ids: set[str] = set()
    verifier_limited_ids: set[str] = set()
    proven_optimal_ids: set[str] = set()
    has_lb_ids: set[str] = set()

    for r in races:
        is_ml = r.get("domain") == "ml" or r.get("source") == "ml_frontier"
        for c in r.get("cases") or []:
            cid = str(c["case_id"])
            cases_by_id[cid] = {
                "race_id": str(r["race_id"]),
                "checker_family": str(r.get("checker_family") or ""),
                "source": str(r.get("source") or ""),
                "is_ml": is_ml,
                "baseline_cost": int(c["baseline_cost"]),
                "reference_cost": int(c["reference_cost"]),
                "bot_eligible": bool(c.get("bot_eligible", True)),
                "headroom_status": str(c.get("headroom_status") or "HEADROOM_UNKNOWN"),
                "lower_bound": c.get("lower_bound"),
            }
            if cases_by_id[cid]["lower_bound"] is not None:
                has_lb_ids.add(cid)
            st = cases_by_id[cid]["headroom_status"]
            if st == "PROVEN_OPTIMAL":
                proven_optimal_ids.add(cid)
            elif st in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED"):
                verifier_limited_ids.add(cid)
            elif st == "COMPUTATIONALLY_EXHAUSTED":
                exhausted_ids.add(cid)
            if cases_by_id[cid]["bot_eligible"]:
                assignable_ids.add(cid)
                if is_ml:
                    ml_assignable_ids.add(cid)

    # Supplement from headroom_report.json when available.
    if headroom_doc:
        for c in headroom_doc.get("cases") or []:
            cid = str(c.get("case_id") or "")
            if cid not in cases_by_id:
                continue
            st = str(c.get("headroom_status") or "")
            if st == "PROVEN_OPTIMAL":
                proven_optimal_ids.add(cid)
            elif st in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED"):
                verifier_limited_ids.add(cid)
            elif st == "COMPUTATIONALLY_EXHAUSTED":
                exhausted_ids.add(cid)
            if c.get("lower_bound") is not None:
                has_lb_ids.add(cid)

    # Ledger-derived telemetry (None if ledger not supplied).
    verified_with_record: int | None = None
    no_record_count: int | None = None
    fresh_ml_cases: int | None = None
    recent_first_discoveries: int | None = None
    recent_repeat_improvements: int | None = None
    recent_marginal_delta_1: int | None = None
    marginal_repeat_share: float | None = None
    distinct_recent_operators: int | None = None
    effective_remaining_cases: int | None = None
    estimated_runway_days: float | None = None

    if ledger_events is not None:
        cutoff_ts = now.timestamp() - recent_hours * 3600.0
        incumbents: dict[str, int] = {}
        first_rec_ts: dict[str, float] = {}
        rec_first = 0
        rec_repeat = 0
        rec_delta_1 = 0
        recent_ops: set[str] = set()

        ordered = sorted(
            ledger_events,
            key=lambda e: str(e.get("recorded_at") or e.get("merged_at") or ""),
        )
        for e in ordered:
            if e.get("is_fixture"):
                continue
            cid = str(e.get("case_id") or "")
            cost = e.get("work_cost")
            if cid not in cases_by_id or cost is None:
                continue
            if not e.get("proof_verified", True):
                continue
            cost_i = int(cost)
            if cost_i <= 0:
                continue
            dt = _parse_iso(e.get("recorded_at") or e.get("merged_at"))
            ts = dt.timestamp() if dt else None
            op = str(e.get("owner_handle") or e.get("owner_id") or "").strip()

            prev = incumbents.get(cid)
            if prev is None:
                incumbents[cid] = cost_i
                if ts is not None:
                    first_rec_ts[cid] = ts
                    if ts >= cutoff_ts:
                        rec_first += 1
                        if op:
                            recent_ops.add(op)
            elif cost_i < prev:
                delta = prev - cost_i
                incumbents[cid] = cost_i
                if ts is not None and ts >= cutoff_ts:
                    rec_repeat += 1
                    if delta == 1:
                        rec_delta_1 += 1
                    if op:
                        recent_ops.add(op)

        verified_with_record = sum(1 for cid in assignable_ids if cid in incumbents)
        no_record_count = len(assignable_ids) - verified_with_record
        excluded_from_effective = proven_optimal_ids | verifier_limited_ids | exhausted_ids
        fresh_ml_cases = sum(
            1 for cid in ml_assignable_ids if cid not in incumbents and cid not in excluded_from_effective
        )
        effective_remaining_cases = sum(
            1 for cid in assignable_ids if cid not in incumbents and cid not in excluded_from_effective
        )
        recent_first_discoveries = rec_first
        recent_repeat_improvements = rec_repeat
        recent_marginal_delta_1 = rec_delta_1
        marginal_repeat_share = round(rec_delta_1 / rec_repeat, 4) if rec_repeat > 0 else None
        distinct_recent_operators = len(recent_ops) if (rec_first + rec_repeat) > 0 else None
        daily_rate = rec_first * (24.0 / recent_hours) if recent_hours > 0 else 0.0
        estimated_runway_days = round(effective_remaining_cases / daily_rate, 2) if daily_rate > 0 else None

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

    by_status = Counter(c["headroom_status"] for c in cases_by_id.values())
    return {
        "schema_version": "rtz-inventory-replenishment-v1",
        "generated_at": now.isoformat().replace("+00:00", "Z"),
        "window_hours": recent_hours,
        "inventory": {
            "open_races": len(races),
            "total_open_cases": len(cases_by_id),
            "assignable_cases": len(assignable_ids),
            "ml_assignable_cases": len(ml_assignable_ids),
            "verified_with_record": verified_with_record,
            "no_record_count": no_record_count,
            "fresh_ml_cases": fresh_ml_cases,
            "effective_remaining_cases": effective_remaining_cases,
            "proven_optimal_cases": len(proven_optimal_ids),
            "exhausted_cases": len(exhausted_ids),
            "verifier_limited_cases": len(verifier_limited_ids),
            "lower_bound_coverage_cases": len(has_lb_ids),
            "reserve_families": reserve_families,
            "pending_only_cases": None,  # Requires live PR queue feed; never fabricated.
            "avg_publication_delay_seconds": None,  # Requires live queue timestamps.
            "by_headroom_status": dict(sorted(by_status.items())),
        },
        "velocity": {
            "recent_first_discoveries": recent_first_discoveries,
            "recent_repeat_improvements": recent_repeat_improvements,
            "recent_marginal_delta_1": recent_marginal_delta_1,
            "marginal_repeat_share": marginal_repeat_share,
            "distinct_recent_operators": distinct_recent_operators,
            "estimated_runway_days": estimated_runway_days,
        },
        "triggers": trig,
        "alerts": alerts,
        "replenishment_needed": len(alerts) > 0,
    }


def _count_reserve_families() -> int:
    count = 0
    if GEN2_BACKLOG_PATH.exists():
        doc = json.loads(GEN2_BACKLOG_PATH.read_text(encoding="utf-8"))
        for f in doc.get("families") or []:
            st = str(f.get("status") or "")
            if st in ("staged", "ready_gen2_wave", "ready_release", "proposed_ready"):
                count += 1
    if GEN3_PORTFOLIO_PATH.exists():
        doc = json.loads(GEN3_PORTFOLIO_PATH.read_text(encoding="utf-8"))
        for f in doc.get("families") or []:
            st = str(f.get("status") or "")
            if st in ("staged", "ready_release", "portfolio_ready", "planned_gen3"):
                count += 1
    return count


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compute Race to Zero inventory & replenishment telemetry.")
    parser.add_argument("--ledger-file", type=Path, help="Path to events/ledger.jsonl")
    parser.add_argument("--ledger-git-ref", type=str, help="Git ref containing events/ledger.jsonl")
    parser.add_argument("--hours", type=float, default=24.0, help="Lookback window for velocity metrics")
    parser.add_argument("--write", type=Path, help="Optional JSON output path")
    args = parser.parse_args(argv)

    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    headroom_doc = json.loads(HEADROOM_PATH.read_text(encoding="utf-8")) if HEADROOM_PATH.exists() else None
    ledger_events = None
    if args.ledger_file:
        ledger_events = _load_ledger_from_file(args.ledger_file)
    elif args.ledger_git_ref:
        ledger_events = _load_ledger_from_git(args.ledger_git_ref)

    report = compute_inventory_report(
        open_doc,
        headroom_doc=headroom_doc,
        ledger_events=ledger_events,
        reserve_families=_count_reserve_families(),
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
