#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Challenge saturation registry & inventory health telemetry.

Pure Python stdlib only. Combines:
- ``challenges/open_races.json`` (open + archived optimal cases)
- ``challenges/registry/problems.json`` (remaining draft families)
- ``challenges/headroom_report.json`` (Lean-proved bounds vs witnesses)
- optional live ``events/ledger.jsonl`` incumbents & activity
- optional pending PR summary
- ``tools.equivalence_audit`` canonical equivalence registry
- optional unverified lower-bound leads (strictly tagged ``unverified_lead``)

Hard invariant:
    Eval count, agent consensus, elapsed time, and unverified lower-bound leads
    may ONLY mark ``SEARCH_PLATEAU`` / ``LOWER_BOUND_PENDING``. They can NEVER
    set ``PROVEN_OPTIMAL``! Only a formal Lean-proved lower bound matching the
    verified upper bound establishes ``PROVEN_OPTIMAL``.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from tools.equivalence_audit import audit_equivalences

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_REGISTRY_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"
DEFAULT_HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_OUT_PATH = REPO_ROOT / "challenges" / "saturation_registry.json"

SCHEMA_VERSION = "rtz-saturation-registry-v1"

ALL_ORTHOGONAL_STATUS_FLAGS: tuple[str, ...] = (
    "OPEN",
    "HEADROOM_DEMONSTRATED",
    "HEADROOM_UNKNOWN",
    "SEARCH_PLATEAU",
    "POTENTIALLY_VERIFIER_LIMITED",
    "VERIFIER_LIMITED",
    "LOWER_BOUND_PENDING",
    "PROVEN_OPTIMAL",
)


def _estimate_difficulty_tier(race: Mapping[str, Any], case: Mapping[str, Any]) -> int:
    """Deterministic Tier 0..5 heuristic when a race lacks an explicit `difficulty_tier`."""
    explicit = case.get("difficulty_tier", race.get("difficulty_tier"))
    if type(explicit) is int and 0 <= explicit <= 5:
        return explicit
    sd = case.get("spec_data") if isinstance(case.get("spec_data"), Mapping) else {}
    block = str(race.get("alg_block") or "")
    submode = str(race.get("alg_submode") or "")
    if block == "perm_schedule":
        n = int(sd.get("num_rows") or 8)
        return 1 if n <= 16 else 2 if n <= 32 else 3 if n <= 64 else 4
    if block == "memsched":
        n = int(sd.get("num_nodes") or 8)
        return 1 if n <= 12 else 2 if n <= 20 else 3 if n <= 32 else 4
    if block == "bitdag":
        n = int(sd.get("num_inputs") or 3)
        return 1 if n <= 4 else 2 if n <= 5 else 3 if n <= 6 else 4
    if block == "dag" and submode == "linear":
        n = int(sd.get("num_inputs") or 4)
        return 1 if n <= 6 else 2 if n <= 8 else 3 if n <= 12 else 4
    if block == "dag" and submode == "arith":
        n = int(sd.get("num_inputs") or 4)
        return 1 if n <= 6 else 2 if n <= 10 else 3 if n <= 16 else 4
    if block == "tropdag":
        n = int(sd.get("num_inputs") or 4)
        return 1 if n <= 6 else 2 if n <= 8 else 3 if n <= 12 else 4
    if block == "commsched":
        r = int(sd.get("num_ranks") or 4)
        c = int(sd.get("num_chunks") or 4)
        return 2 if r * c <= 16 else 3 if r * c <= 64 else 4
    if block == "network":
        w = int(sd.get("width") or 8)
        return 1 if w <= 8 else 2 if w <= 16 else 3 if w <= 32 else 4
    if block in ("tiles", "groups"):
        r = int(sd.get("rows") or len(sd.get("expected_counts") or []) or 8)
        return 1 if r <= 8 else 2 if r <= 12 else 3 if r <= 24 else 4
    return 2


def _load_ledger_activity(ledger_path: Path | None) -> dict[str, Any]:
    """Summarize live `plan_evaluated` ledger activity per case without mutating anything."""
    by_case: dict[str, dict[str, Any]] = {}
    timestamps: list[str] = []
    if ledger_path is None or not ledger_path.is_file():
        return {"by_case": by_case, "event_count": 0, "span_days": 0.0}
    raw_lines = ledger_path.read_text(encoding="utf-8").splitlines()
    for line in raw_lines:
        s = line.strip()
        if not s:
            continue
        try:
            ev = json.loads(s)
        except json.JSONDecodeError:
            continue
        if ev.get("type") != "plan_evaluated":
            continue
        ts = str(ev.get("recorded_at") or "")
        if ts:
            timestamps.append(ts)
        case_costs = ev.get("case_costs")
        if not isinstance(case_costs, Mapping):
            cid = ev.get("case_id")
            if cid and type(ev.get("work_cost")) is int:
                case_costs = {str(cid): int(ev["work_cost"])}
            else:
                case_costs = {}
        for cid, cost in case_costs.items():
            if type(cost) is not int:
                continue
            entry = by_case.setdefault(
                str(cid),
                {
                    "submissions": 0,
                    "improvements": 0,
                    "incumbent_cost": None,
                    "last_improvement_utc": None,
                    "authorship_modes": Counter(),
                },
            )
            entry["submissions"] += 1
            mode = str(ev.get("authorship_mode") or ("agent" if ev.get("agent_id") else "human"))
            entry["authorship_modes"][mode] += 1
            if entry["incumbent_cost"] is None or cost < entry["incumbent_cost"]:
                entry["incumbent_cost"] = cost
                entry["improvements"] += 1
                entry["last_improvement_utc"] = ts
    span_days = 0.0
    if len(timestamps) >= 2:
        try:
            dts = sorted(datetime.fromisoformat(t.replace("Z", "+00:00")) for t in timestamps)
            span_days = max(0.0, (dts[-1] - dts[0]).total_seconds() / 86400.0)
        except ValueError:
            span_days = 0.0
    return {
        "by_case": by_case,
        "event_count": sum(v["submissions"] for v in by_case.values()),
        "span_days": span_days,
    }


def _compute_case_flags(
    *,
    is_draft: bool,
    headroom_case: Mapping[str, Any],
    case_obj: Mapping[str, Any],
    ledger_case: Mapping[str, Any] | None,
    pending_pr_info: Mapping[str, Any] | None,
    unverified_lead: Mapping[str, Any] | None,
    search_signals: Mapping[str, Any] | None,
    plateau_min_submissions: int,
) -> tuple[list[str], str, int | None, int | None, dict[str, Any] | None]:
    """Compute orthogonal status flags enforcing plateau != PROVEN_OPTIMAL invariant."""
    flags: list[str] = []
    if is_draft:
        return ["HEADROOM_UNKNOWN"], "draft", None, None, None

    h_status = str(headroom_case.get("headroom_status") or case_obj.get("headroom_status") or "HEADROOM_UNKNOWN")
    css = str(case_obj.get("search_space_status") or "open")
    lb_val = headroom_case.get("lower_bound")
    lb_thm = headroom_case.get("lower_bound_theorem")
    ref_cost = case_obj.get("reference_cost")
    inc_cost = (
        ledger_case["incumbent_cost"]
        if (ledger_case and ledger_case.get("incumbent_cost") is not None)
        else ref_cost
    )

    # STRICT INVARIANT: Only formally proved Lean lower bound matching upper bound grants PROVEN_OPTIMAL.
    is_formally_optimal = (
        h_status == "PROVEN_OPTIMAL"
        and bool(lb_thm)
        and type(lb_val) is int
        and type(inc_cost) is int
        and lb_val == inc_cost
    )
    if is_formally_optimal:
        return ["PROVEN_OPTIMAL"], "optimal", inc_cost, lb_val, None

    flags.append("OPEN")

    if h_status == "VERIFIER_LIMITED" or css == "verifier_limited":
        flags.append("VERIFIER_LIMITED")
    elif h_status == "POTENTIALLY_VERIFIER_LIMITED" or css == "potentially_verifier_limited":
        flags.append("POTENTIALLY_VERIFIER_LIMITED")

    # Headroom flag (check verified ledger beat vs reference too).
    witness_cost = headroom_case.get("witness_cost")
    ledger_beat_ref = (
        type(inc_cost) is int and type(ref_cost) is int and inc_cost < ref_cost
    )
    witness_beat_ref = (
        type(witness_cost) is int and type(ref_cost) is int and witness_cost < ref_cost
    )
    if h_status == "HEADROOM_DEMONSTRATED" or ledger_beat_ref or witness_beat_ref:
        flags.append("HEADROOM_DEMONSTRATED")
    else:
        flags.append("HEADROOM_UNKNOWN")

    # Heuristic / empirical plateau signals NEVER promote to PROVEN_OPTIMAL.
    subs = int((ledger_case or {}).get("submissions") or 0)
    sig = search_signals or {}
    eval_count = int(sig.get("eval_count") or 0)
    agent_consensus = bool(sig.get("agent_consensus", False))
    elapsed_hours = float(sig.get("elapsed_hours") or 0.0)
    no_recent_gain = bool(sig.get("stalled", False))

    plateau = (
        subs >= plateau_min_submissions
        or eval_count >= 100_000
        or agent_consensus
        or elapsed_hours >= 24.0
        or no_recent_gain
    )
    if plateau:
        flags.append("SEARCH_PLATEAU")
        flags.append("LOWER_BOUND_PENDING")

    lead_out: dict[str, Any] | None = None
    if unverified_lead:
        lead_out = {
            "evidence_status": "unverified_lead",
            "claimed_lower_bound": unverified_lead.get("claimed_lower_bound"),
            "source_ref": str(unverified_lead.get("source_ref") or "community_lead"),
            "note": str(unverified_lead.get("note") or "Informal lead; NOT a formal Lean proof."),
        }
        if "LOWER_BOUND_PENDING" not in flags:
            flags.append("LOWER_BOUND_PENDING")
    elif plateau or (type(lb_val) is not int):
        # Open cases without a formal lower bound naturally await a lower-bound proof.
        if pending_pr_info and int(pending_pr_info.get("open_prs") or 0) > 0 and "LOWER_BOUND_PENDING" not in flags:
            flags.append("LOWER_BOUND_PENDING")

    # Keep canonical order matching ALL_ORTHOGONAL_STATUS_FLAGS.
    ordered = [f for f in ALL_ORTHOGONAL_STATUS_FLAGS if f in flags]
    return ordered, "open", inc_cost, lb_val if type(lb_val) is int else None, lead_out


def build_saturation_registry(
    open_races_doc: Mapping[str, Any],
    *,
    registry_doc: Mapping[str, Any] | None = None,
    headroom_doc: Mapping[str, Any] | None = None,
    ledger_path: Path | None = None,
    pending_pr_summary: Mapping[str, Any] | None = None,
    equivalence_doc: Mapping[str, Any] | None = None,
    unverified_leads: Mapping[str, Mapping[str, Any]] | None = None,
    search_signals: Mapping[str, Mapping[str, Any]] | None = None,
    plateau_min_submissions: int = 3,
) -> dict[str, Any]:
    """Build complete saturation registry + inventory health telemetry."""
    eq_doc = equivalence_doc if equivalence_doc is not None else audit_equivalences(open_races_doc)
    case_to_group = eq_doc.get("case_to_group_id") or {}
    hr_by_race = (headroom_doc or {}).get("by_race_id") or {}
    ledger_info = _load_ledger_activity(ledger_path)
    ledger_by_case = ledger_info["by_case"]
    pending_by_case = (pending_pr_summary or {}).get("by_case_id") or {}
    leads_map = unverified_leads or {}
    signals_map = search_signals or {}

    races_out: dict[str, dict[str, Any]] = {}
    cases_out: dict[str, dict[str, Any]] = {}
    flag_counts: Counter[str] = Counter()
    tier_dist: Counter[str] = Counter()
    open_race_ids: set[str] = set()

    for race in open_races_doc.get("races") or open_races_doc.get("open_races") or []:
        rid = str(race.get("race_id") or race.get("id") or "")
        open_race_ids.add(rid)
        sv = int(race.get("spec_version") or 1)
        hr_race = hr_by_race.get(rid) or {}
        hr_cases = hr_race.get("cases") or {}
        race_flags: set[str] = set()
        race_case_ids: list[str] = []

        for case in race.get("cases") or []:
            cid = str(case.get("case_id") or "")
            race_case_ids.append(cid)
            tier = _estimate_difficulty_tier(race, case)
            tier_dist[f"tier_{tier}"] += 1
            hr_case = hr_cases.get(cid) or {}
            l_case = ledger_by_case.get(cid)
            flags, life_state, inc_cost, lb_val, lead_out = _compute_case_flags(
                is_draft=False,
                headroom_case=hr_case,
                case_obj=case,
                ledger_case=l_case,
                pending_pr_info=pending_by_case.get(cid),
                unverified_lead=leads_map.get(cid),
                search_signals=signals_map.get(cid),
                plateau_min_submissions=plateau_min_submissions,
            )
            for f in flags:
                flag_counts[f] += 1
                race_flags.add(f)

            cases_out[cid] = {
                "case_id": cid,
                "race_id": rid,
                "spec_version": sv,
                "bucket": "archived_optimal" if "PROVEN_OPTIMAL" in flags else "open",
                "lifecycle_state": life_state,
                "status_flags": flags,
                "difficulty_tier": tier,
                "baseline_cost": case.get("baseline_cost"),
                "reference_cost": case.get("reference_cost"),
                "incumbent_cost": inc_cost,
                "lower_bound": lb_val,
                "lower_bound_theorem": hr_case.get("lower_bound_theorem") if "PROVEN_OPTIMAL" in flags else None,
                "unverified_lower_bound_lead": lead_out,
                "equivalence_group_id": case_to_group.get(cid),
                "verified_submission_count": int((l_case or {}).get("submissions") or 0),
                "verified_improvement_count": int((l_case or {}).get("improvements") or 0),
                "last_improvement_utc": (l_case or {}).get("last_improvement_utc"),
                "authorship_modes": dict((l_case or {}).get("authorship_modes") or {}),
            }

        races_out[rid] = {
            "race_id": rid,
            "spec_version": sv,
            "bucket": "archived_optimal" if race_flags == {"PROVEN_OPTIMAL"} else "open",
            "checker_family": race.get("checker_family"),
            "alg_block": race.get("alg_block"),
            "alg_submode": race.get("alg_submode"),
            "status_flags": [f for f in ALL_ORTHOGONAL_STATUS_FLAGS if f in race_flags],
            "case_ids": race_case_ids,
        }

    # Draft families from registry/problems.json (read-only awareness).
    draft_families: list[str] = []
    draft_cases = 0
    if isinstance(registry_doc, Mapping):
        for fam in registry_doc.get("families") or []:
            fid = str(fam.get("id") or "")
            if fid and fid not in open_race_ids:
                draft_families.append(fid)
                draft_cases += len(fam.get("cases") or [])

    total_active_cases = len(cases_out)
    formally_optimal = flag_counts["PROVEN_OPTIMAL"]
    verifier_limited = sum(
        1 for c in cases_out.values() if "VERIFIER_LIMITED" in c["status_flags"]
    )
    plateau_cases = sum(
        1 for c in cases_out.values() if "SEARCH_PLATEAU" in c["status_flags"]
    )
    search_ready = sum(
        1
        for c in cases_out.values()
        if "OPEN" in c["status_flags"]
        and "VERIFIER_LIMITED" not in c["status_flags"]
        and "PROVEN_OPTIMAL" not in c["status_flags"]
    )
    with_formal_lb = sum(
        1 for c in cases_out.values() if c["lower_bound"] is not None and "PROVEN_OPTIMAL" in c["status_flags"]
    )
    lb_coverage_pct = round(100.0 * with_formal_lb / total_active_cases, 2) if total_active_cases else 0.0

    # Estimate runway in days at current observed solve/saturation rate (null when insufficient data).
    estimated_days: float | None = None
    span_days = float(ledger_info["span_days"])
    if span_days > 0.01 and (formally_optimal + plateau_cases) > 0:
        solve_rate_per_day = (formally_optimal + plateau_cases) / max(span_days, 1.0)
        estimated_days = round(search_ready / solve_rate_per_day, 1)

    if search_ready < 30:
        rec = "Replenish: stage harder Tier 2-4 successors immediately (search-ready pool < 30 cases)."
    elif plateau_cases > search_ready * 0.25:
        rec = "Prioritise formal lower-bound closures & harder v2 successors for plateaued cases."
    elif tier_dist.get("tier_3", 0) + tier_dist.get("tier_4", 0) < 15:
        rec = "Stage more Tier 3-4 challenges to challenge frontier agents."
    else:
        rec = "Healthy search-ready inventory; monitor plateaued cases for formal lower-bound opportunities."

    return {
        "schema_version": SCHEMA_VERSION,
        "generated_by": "tools/saturation_registry.py",
        "generated_at_utc": datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "all_status_flags": list(ALL_ORTHOGONAL_STATUS_FLAGS),
        "invariant_note": (
            "Eval count, agent consensus, elapsed time, and unverified lower-bound leads "
            "may ONLY set SEARCH_PLATEAU / LOWER_BOUND_PENDING; never PROVEN_OPTIMAL."
        ),
        "inventory_health": {
            "total_packaged_races": len(races_out),
            "total_packaged_cases": total_active_cases,
            "draft_families_remaining": len(draft_families),
            "draft_cases_remaining": draft_cases,
            "search_ready_cases": search_ready,
            "saturated_or_plateau_cases": plateau_cases,
            "formally_optimal_cases": formally_optimal,
            "verifier_limited_cases": verifier_limited,
            "equivalent_instance_pct": eq_doc.get("duplicate_percentage", 0.0),
            "constraint_variant_pct": eq_doc.get("constraint_variant_percentage", 0.0),
            "lower_bound_coverage_pct": lb_coverage_pct,
            "tier_distribution": {f"tier_{t}": int(tier_dist.get(f"tier_{t}", 0)) for t in range(6)},
            "ledger_plan_evaluated_events": ledger_info["event_count"],
            "estimated_inventory_days_at_current_rate": estimated_days,
            "recommended_next_action": rec,
        },
        "counts_by_flag": {f: int(flag_counts.get(f, 0)) for f in ALL_ORTHOGONAL_STATUS_FLAGS},
        "races": races_out,
        "cases": cases_out,
        "draft_family_ids": sorted(draft_families),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build challenge saturation registry & inventory health report.")
    parser.add_argument("--open-races", type=Path, default=DEFAULT_OPEN_RACES_PATH)
    parser.add_argument("--registry", type=Path, default=DEFAULT_REGISTRY_PATH)
    parser.add_argument("--headroom", type=Path, default=DEFAULT_HEADROOM_PATH)
    parser.add_argument("--ledger", type=Path, default=None)
    parser.add_argument("--equivalence-registry", type=Path, default=None)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)

    open_doc = json.loads(args.open_races.read_text(encoding="utf-8"))
    reg_doc = json.loads(args.registry.read_text(encoding="utf-8")) if args.registry.is_file() else None
    hr_doc = json.loads(args.headroom.read_text(encoding="utf-8")) if args.headroom.is_file() else None
    eq_doc = (
        json.loads(args.equivalence_registry.read_text(encoding="utf-8"))
        if args.equivalence_registry and args.equivalence_registry.is_file()
        else None
    )
    rep = build_saturation_registry(
        open_doc,
        registry_doc=reg_doc,
        headroom_doc=hr_doc,
        ledger_path=args.ledger,
        equivalence_doc=eq_doc,
    )
    if args.write:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {args.out}")
    else:
        print(json.dumps({"inventory_health": rep["inventory_health"], "counts_by_flag": rep["counts_by_flag"]}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
