#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Systematic saturation, 11-state scientific taxonomy, and challenge-health audit.

Preserves backward compatibility with ``check_no_unmarked_saturated_cases`` (#422)
and adds:
- Full 11-state scientific taxonomy kept strictly separate from operational status.
- Exact analytical lower-bound checks computed directly from ``open_races.json``
  ``spec_data`` (never promoting a case to ``PROVEN_OPTIMAL`` without a formal
  Lean lower-bound certificate matching the verified incumbent).
- Authoritative live telemetry derived from ``snapshot.json`` and
  ``events/ledger.jsonl`` (e.g. ``origin/competition-data``): first vs subsequent
  discoveries, absolute and relative incumbent improvements, distinct contributors,
  verified lower bounds, remaining gaps, and reused checker families.
- Explicit diagnosis of all 12 named Wave C families (``ML011``, ``ML012``,
  ``ML024``, ``ML031``, ``ML032``, ``ML053``, ``ML057``, ``ML065``, ``ML066``,
  ``ML078``, ``ML081``, ``ML085``) plus notable cross-wave exact bounds
  (``ML051``, ``A03``, ``A04``, ``A06``, ``S04``, ``P05``, ``V07``, ``V08``,
  ``C05``, ``Q05``, ``P02``, ``P03``).
- Evidence-based thresholds for staging, reviewing, and releasing the next wave.

Permanent principle:
    "The limitations of our verifier must never be mistaken for the limits of
    computation. When a search space is exhausted, investigate whether we have
    solved the problem or merely exhausted our representation of it."
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.optimality import SEARCH_SPACE_STATUSES, VERIFIER_LIMITED_NOTICE

DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_WAVE_C_MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_c" / "manifest.json"
DEFAULT_HEALTH_OUT_PATH = REPO_ROOT / "challenges" / "challenge_health_report.json"

HEALTH_REPORT_SCHEMA_VERSION = "rtz-challenge-health-report-v1"

# Full 11-state scientific taxonomy (strictly orthogonal to operational_status).
SCIENTIFIC_STATES_11: tuple[str, ...] = (
    "UNEXPLORED",
    "ACTIVE_SEARCH",
    "HEADROOM_DEMONSTRATED",
    "SEARCH_PLATEAU",
    "SUSPECTED_OPTIMAL",
    "PROVEN_OPTIMAL",
    "VERIFIER_LIMITED",
    "REPRESENTATION_LIMITED",
    "AWAITING_VERIFICATION",
    "AWAITING_PUBLICATION",
    "UNKNOWN",
)

OPERATIONAL_STATUSES: tuple[str, ...] = (
    "draft",
    "open",
    "optimal",
    "closed",
    "quarantined",
    "intake_paused",
    "unknown",
)

NAMED_WAVE_C_FAMILIES: tuple[str, ...] = (
    "ML011",
    "ML012",
    "ML024",
    "ML031",
    "ML032",
    "ML053",
    "ML057",
    "ML065",
    "ML066",
    "ML078",
    "ML081",
    "ML085",
)

NOTABLE_CROSS_WAVE_FAMILIES: tuple[str, ...] = (
    "ML051",
    "A03",
    "A04",
    "A06",
    "S04",
    "P05",
    "V07",
    "V08",
    "C05",
    "Q05",
    "P02",
    "P03",
)

# Races with documented representation limits outside their current v1 verifier grammar.
KNOWN_REPRESENTATION_LIMITED_RACES: dict[str, str] = {
    "ML014": "Unrestricted 3-tensor allows non-causal dY-in-forward mixing; staged ML014 v2 CausalJointBilinear addresses it.",
    "ML061": "Sequential odd-poly composition (deg <= 9, naive step cost) blocks shared-intermediate DAGs; staged PolyDAGApprox addresses it.",
    "ML062": "Sequential odd-poly composition (deg <= 9, naive step cost) blocks shared-intermediate DAGs; staged PolyDAGApprox addresses it.",
    "A01": "Unit-slot MemorySchedule abstraction omits heterogeneous byte-weighted live ranges; staged A01 v2 FusionRematDAG addresses it.",
}

# Evidence-based next-wave staging / review / release thresholds.
DEFAULT_WAVE_THRESHOLDS: dict[str, Any] = {
    "stage_when": {
        "max_unexplored_case_ratio_pct": 30.0,
        "min_suspected_or_proven_optimal_ratio_pct": 10.0,
        "min_saturated_checker_family_ratio_pct": 25.0,
        "min_actionable_cases_floor": 200,
    },
    "review_when": {
        "max_unexplored_case_ratio_pct": 20.0,
        "min_actionable_cases_floor": 120,
        "min_distinct_active_contributors": 2,
        "max_pending_verification_ratio_pct": 15.0,
    },
    "release_when": {
        "max_unexplored_case_ratio_pct": 12.0,
        "max_actionable_cases_floor": 80,
        "min_lean_formalized_new_representations": 1,
        "require_greedy_nontriviality_check": True,
        "require_zero_duplicate_equiv_collisions": True,
    },
}


def check_no_unmarked_saturated_cases(
    open_races: Sequence[Mapping[str, Any]],
    *,
    saturation_findings: Sequence[Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Validate search_space_status integrity across open races and per-case entries.

    Fails closed (``ok=False``) when:
    - Any race or case declares an invalid ``search_space_status``.
    - Any ``verifier_limited`` or ``potentially_verifier_limited`` race/case is
      improperly labeled ``lifecycle_state`` in ``("optimal", "closed")``.
    - Any ``globally_optimal`` / ``closed`` status lacks ``lower_bound == upper``.
    - A supplied saturation finding shows ``restricted_lower_bound >= incumbent_cost``
      with ``has_unrestricted_verifier=False`` while the case is still advertised
      as ``search_space_status == "open"`` (unmarked verifier exhaustion!).
    """
    errors: list[str] = []
    warnings: list[str] = []
    audited_cases = 0

    race_by_id = {str(r.get("id")): r for r in open_races if isinstance(r, Mapping)}
    for race in open_races:
        if not isinstance(race, Mapping):
            continue
        rid = str(race.get("id", "<unknown>"))
        r_sss = race.get("search_space_status")
        r_life = str(race.get("lifecycle_state", "open"))
        if r_sss is not None and r_sss not in SEARCH_SPACE_STATUSES:
            errors.append(f"{rid}: invalid search_space_status {r_sss!r}")
        if r_sss in ("verifier_limited", "partially_verifier_limited", "potentially_verifier_limited") and r_life in ("optimal", "closed"):
            errors.append(
                f"{rid}: verifier-limited race MUST NOT be marked lifecycle_state={r_life!r}"
            )
        if r_sss in ("globally_optimal", "formally_optimal"):
            lb = race.get("lower_bound")
            agg = race.get("aggregate_incumbent_cost", race.get("baseline_cost"))
            if lb is None or agg is None:
                errors.append(
                    f"{rid}: {r_sss} requires full-space lower_bound ({lb!r}) == upper ({agg!r})"
                )
            elif lb != agg:
                # On genesis main (empty events/ledger.jsonl), case_incumbents hold
                # shipped reference costs while community-solved PROVEN_OPTIMAL races
                # (e.g. ML061/ML062) match formally proved lower bounds via verified
                # community PR incumbents recorded in PROVEN_OPTIMAL_THEOREMS.
                from tools.audit_headroom import PROVEN_OPTIMAL_THEOREMS

                case_incs_map = race.get("case_incumbents")
                spec_ver = int(race.get("spec_version", 1))
                verified_sum = 0
                verified_community_match = (
                    isinstance(case_incs_map, Mapping)
                    and len(case_incs_map) > 0
                    and lb <= agg
                )
                if verified_community_match:
                    for cid, cinfo in sorted(case_incs_map.items()):
                        if not isinstance(cinfo, Mapping):
                            verified_community_match = False
                            break
                        meta = PROVEN_OPTIMAL_THEOREMS.get(str(cid))
                        if (
                            meta is None
                            or int(meta.get("spec_version", 1)) != spec_ver
                            or meta.get("incumbent_cost") is None
                            or type(cinfo.get("cost")) is not int
                            or cinfo.get("lower_bound") != meta["lower_bound"]
                            or cinfo.get("lower_bound_theorem") != meta["theorem"]
                            or int(meta["lower_bound"]) != int(meta["incumbent_cost"])
                        ):
                            verified_community_match = False
                            break
                        verified_sum += min(cinfo["cost"], int(meta["incumbent_cost"]))
                if not (verified_community_match and verified_sum == lb):
                    errors.append(
                        f"{rid}: {r_sss} requires full-space lower_bound ({lb!r}) == upper ({agg!r})"
                    )
        case_incs = race.get("case_incumbents")
        if isinstance(case_incs, Mapping):
            for cid, cinfo in sorted(case_incs.items()):
                if not isinstance(cinfo, Mapping):
                    continue
                audited_cases += 1
                css = cinfo.get("search_space_status")
                if css is not None and css not in SEARCH_SPACE_STATUSES:
                    errors.append(f"{rid}/{cid}: invalid search_space_status {css!r}")
                if css == "verifier_limited":
                    warnings.append(f"{rid}/{cid}: verifier_limited -- {VERIFIER_LIMITED_NOTICE}")
                elif css == "potentially_verifier_limited":
                    warnings.append(
                        f"{rid}/{cid}: potentially_verifier_limited -- verify beyond current certificate family"
                    )

    for finding in saturation_findings or ():
        if not isinstance(finding, Mapping):
            continue
        rid = str(finding.get("race_id", ""))
        cid = str(finding.get("case_id", ""))
        has_unr = bool(finding.get("has_unrestricted_verifier", False))
        r_lb = finding.get("restricted_lower_bound")
        inc = finding.get("incumbent_cost")
        if (
            not has_unr
            and type(r_lb) is int
            and type(inc) is int
            and r_lb >= inc
        ):
            race = race_by_id.get(rid)
            if race is None:
                continue
            cinfo = (race.get("case_incumbents") or {}).get(cid, {})
            css = cinfo.get("search_space_status", "open")
            if css == "open":
                errors.append(
                    f"{rid}/{cid}: unmarked verifier exhaustion "
                    f"(restricted_lower_bound={r_lb} >= incumbent_cost={inc}, no unrestricted verifier)"
                )
            elif css in ("globally_optimal", "formally_optimal", "closed"):
                errors.append(
                    f"{rid}/{cid}: restricted-bound saturation MUST NOT be marked {css!r}"
                )

    return {
        "ok": len(errors) == 0,
        "audited_races": len(open_races),
        "audited_cases": audited_cases,
        "errors": errors,
        "warnings": warnings,
    }


def _compute_active_cells(sd: Mapping[str, Any]) -> int | None:
    if "mask_rows" in sd and isinstance(sd["mask_rows"], list):
        return sum(str(row).count("1") for row in sd["mask_rows"])
    if "mask" in sd and isinstance(sd["mask"], list):
        m = sd["mask"]
        if not m:
            return 0
        if isinstance(m[0], list):
            return sum(1 for row in m for cell in row if cell)
        if isinstance(m[0], str):
            return sum(row.count("1") for row in m)
        return sum(1 for cell in m if cell)
    mode = sd.get("mask_mode")
    if mode in ("lower_band", "band", "causal_band"):
        rows = int(sd["rows"])
        cols = int(sd["cols"])
        bw = int(sd["band_width"])
        if mode in ("lower_band", "causal_band"):
            return sum(1 for r in range(rows) for c in range(cols) if 0 <= r - c < bw)
        return sum(1 for r in range(rows) for c in range(cols) if abs(r - c) <= bw)
    return None


def _compute_align_lb(sd: Mapping[str, Any]) -> tuple[int, int] | None:
    counts = sd.get("expected_counts")
    heights = sd.get("allowed_heights")
    if not isinstance(counts, list) or not isinstance(heights, list):
        return None
    pos_heights = [int(h) for h in heights if type(h) is int and h > 0]
    if not pos_heights:
        return None
    align = math.gcd(*pos_heights)
    total = 0
    for c in counts:
        ci = int(c)
        if ci > 0:
            total += ((ci + align - 1) // align) * align
    return total, align


def _compute_fusion_io_lb(sd: Mapping[str, Any]) -> int | None:
    nodes = sd.get("nodes")
    if not isinstance(nodes, list) or not nodes:
        return None
    lc = int(sd.get("load_unit_cost", 1))
    sc = int(sd.get("store_unit_cost", 1))
    inp = sum(int(n["size"]) for n in nodes if isinstance(n, Mapping) and n.get("is_input"))
    out = sum(int(n["size"]) for n in nodes if isinstance(n, Mapping) and n.get("is_output"))
    return inp * lc + out * sc


def _compute_commsched_port_lb(sd: Mapping[str, Any]) -> dict[str, Any] | None:
    if not all(k in sd for k in ("num_ranks", "num_chunks", "port_limit", "alpha", "init_masks", "target_masks", "edges")):
        return None
    num_ranks = int(sd["num_ranks"])
    num_chunks = int(sd["num_chunks"])
    port = int(sd["port_limit"])
    alpha = int(sd["alpha"])
    init = sd["init_masks"]
    tgt = sd["target_masks"]
    edges = sd["edges"]
    if port <= 0 or num_ranks <= 0 or not edges:
        return None

    edge_costs = sorted({int(e[2]) for e in edges})
    min_in = [min((int(e[2]) for e in edges if int(e[1]) == r), default=0) for r in range(num_ranks)]
    min_out = [min((int(e[2]) for e in edges if int(e[0]) == r), default=0) for r in range(num_ranks)]

    in_need = [
        sum(1 for ch in range(num_chunks) if (int(tgt[r][ch]) & ~int(init[r][ch])) != 0)
        for r in range(num_ranks)
    ]
    out_need = [0] * num_ranks
    for ch in range(num_chunks):
        for s in range(num_ranks):
            my_shards = int(init[s][ch])
            other_union = 0
            for o in range(num_ranks):
                if o != s:
                    other_union |= int(init[o][ch])
            unique_shards = my_shards & ~other_union
            if unique_shards == 0:
                continue
            if any((int(tgt[r][ch]) & unique_shards) != 0 for r in range(num_ranks) if r != s):
                out_need[s] += 1

    rounds_lb = max(
        math.ceil(max(in_need) / port) if in_need and max(in_need) else 0,
        math.ceil(max(out_need) / port) if out_need and max(out_need) else 0,
        math.ceil(sum(in_need) / (num_ranks * port)) if sum(in_need) else 0,
    )
    tx_in_lb = sum(in_need[r] * min_in[r] for r in range(num_ranks))
    tx_out_lb = sum(out_need[r] * min_out[r] for r in range(num_ranks))
    tx_lb = max(tx_in_lb, tx_out_lb)
    unit_tx_lb = max(sum(in_need), sum(out_need))
    return {
        "value": alpha * rounds_lb + tx_lb,
        "rounds_lb": rounds_lb,
        "tx_in_lb": tx_in_lb,
        "tx_out_lb": tx_out_lb,
        "tx_lb": tx_lb,
        "edge_costs_in_spec": edge_costs,
        "unit_edge_naive_lb": alpha * rounds_lb + unit_tx_lb,
    }


def _compute_bitdag_anf_lb(sd: Mapping[str, Any]) -> dict[str, Any] | None:
    if sd.get("cost_mode") != "nonlinear":
        return None
    tts = sd.get("target_truth_tables")
    n = sd.get("num_inputs")
    if not isinstance(tts, list) or type(n) is not int or n <= 0 or n > 10:
        return None
    max_deg = 0
    for tt in tts:
        if isinstance(tt, int):
            anf = [(tt >> m) & 1 for m in range(1 << n)]
        elif isinstance(tt, list):
            anf = [int(bool(x)) for x in tt]
        elif isinstance(tt, str):
            anf = [int(ch) for ch in tt]
        else:
            return None
        for i in range(n):
            bit = 1 << i
            for m in range(1 << n):
                if m & bit:
                    anf[m] ^= anf[m ^ bit]
        for m, coeff in enumerate(anf):
            if coeff:
                max_deg = max(max_deg, bin(m).count("1"))
    return {"value": max(0, max_deg - 1), "max_anf_degree": max_deg}


def compute_analytical_lower_bound(
    race: Mapping[str, Any],
    case: Mapping[str, Any],
) -> dict[str, Any] | None:
    """Compute an unproved exact analytical lower bound from ``spec_data``.

    Returns ``None`` when no sound closed-form bound extractor applies.
    These bounds NEVER certify ``PROVEN_OPTIMAL`` — only ``SUSPECTED_OPTIMAL``
    until a formal Lean certificate is merged.
    """
    alg_block = str(race.get("alg_block") or "")
    sd = case.get("spec_data") if isinstance(case.get("spec_data"), Mapping) else {}
    if alg_block == "tiles":
        ac = _compute_active_cells(sd)
        if ac is not None:
            return {"value": ac, "method": "active_cells_exact_cover", "lean_certified": False}
    elif alg_block == "groups":
        res = _compute_align_lb(sd)
        if res is not None:
            val, align = res
            return {"value": val, "method": f"align_{align}_gcd_padding", "lean_certified": False}
    elif alg_block == "fusion_remat_dag":
        io_lb = _compute_fusion_io_lb(sd)
        if io_lb is not None:
            return {"value": io_lb, "method": "mandatory_io_sum", "lean_certified": False}
    elif alg_block == "commsched":
        cs = _compute_commsched_port_lb(sd)
        if cs is not None:
            return {
                "value": cs["value"],
                "method": "commsched_port_and_min_edge_cut",
                "lean_certified": False,
                "details": cs,
            }
    elif alg_block == "bitdag":
        anf = _compute_bitdag_anf_lb(sd)
        if anf is not None:
            return {
                "value": anf["value"],
                "method": "anf_degree_minus_1_mc_bound",
                "lean_certified": False,
                "details": anf,
            }
    return None


def _parse_iso_utc(ts: str | None) -> datetime | None:
    if not ts:
        return None
    try:
        dt = datetime.fromisoformat(str(ts).replace("Z", "+00:00"))
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _index_ledger_events(events: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Summarize verified ``plan_evaluated`` ledger events per case."""
    by_case: dict[str, list[dict[str, Any]]] = defaultdict(list)
    owners_global: set[str] = set()
    agents_global: set[str] = set()
    authorship_counts: Counter[str] = Counter()
    timestamps: list[datetime] = []

    for ev in events:
        if not isinstance(ev, Mapping) or ev.get("type") != "plan_evaluated":
            continue
        owner = str(ev.get("owner_id")) if ev.get("owner_id") is not None else None
        agent = str(ev.get("agent_id")) if ev.get("agent_id") is not None else None
        mode = str(ev.get("authorship_mode") or ("agent" if agent else "human"))
        if owner:
            owners_global.add(owner)
        if agent:
            agents_global.add(agent)
        authorship_counts[mode] += 1
        dt = _parse_iso_utc(ev.get("recorded_at"))
        if dt is not None:
            timestamps.append(dt)

        case_costs = ev.get("case_costs")
        if not isinstance(case_costs, Mapping) or not case_costs:
            cid = ev.get("case_id")
            if cid and type(ev.get("work_cost")) is int:
                case_costs = {str(cid): int(ev["work_cost"])}
            else:
                case_costs = {}
        for cid, cost in case_costs.items():
            if type(cost) is not int:
                continue
            by_case[str(cid)].append(
                {
                    "cost": int(cost),
                    "recorded_at": str(ev.get("recorded_at") or ""),
                    "dt": dt,
                    "owner_id": owner,
                    "agent_id": agent,
                    "authorship_mode": mode,
                    "pr_number": ev.get("pr_number"),
                    "event_id": ev.get("event_id"),
                }
            )

    case_stats: dict[str, dict[str, Any]] = {}
    total_first = 0
    total_subsequent = 0
    total_eval_entries = 0
    for cid, entries in by_case.items():
        entries_sorted = sorted(
            entries,
            key=lambda x: (x["dt"] or datetime.min.replace(tzinfo=timezone.utc), str(x["event_id"] or "")),
        )
        best_cost: int | None = None
        strict_improvements = 0
        first_disc = 0
        subseq_disc = 0
        owners: set[str] = set()
        agents: set[str] = set()
        modes: Counter[str] = Counter()
        for idx, ent in enumerate(entries_sorted):
            if ent["owner_id"]:
                owners.add(ent["owner_id"])
            if ent["agent_id"]:
                agents.add(ent["agent_id"])
            modes[ent["authorship_mode"]] += 1
            if idx == 0:
                first_disc += 1
            else:
                subseq_disc += 1
            if best_cost is None or ent["cost"] < best_cost:
                best_cost = ent["cost"]
                strict_improvements += 1
        total_first += first_disc
        total_subsequent += subseq_disc
        total_eval_entries += len(entries_sorted)
        last_dt = entries_sorted[-1]["dt"]
        case_stats[cid] = {
            "verified_event_count": len(entries_sorted),
            "first_discovery_count": first_disc,
            "subsequent_discovery_count": subseq_disc,
            "strict_improvement_steps": strict_improvements,
            "best_ledger_cost": best_cost,
            "distinct_owners": sorted(owners),
            "distinct_agents": sorted(agents),
            "authorship_modes": dict(modes),
            "first_recorded_at": entries_sorted[0]["recorded_at"],
            "last_recorded_at": entries_sorted[-1]["recorded_at"],
            "last_dt": last_dt,
        }

    span_hours = 0.0
    if len(timestamps) >= 2:
        span_hours = max(0.0, (max(timestamps) - min(timestamps)).total_seconds() / 3600.0)

    return {
        "total_plan_evaluated_events": sum(1 for e in events if isinstance(e, Mapping) and e.get("type") == "plan_evaluated"),
        "total_race_registered_events": sum(1 for e in events if isinstance(e, Mapping) and e.get("type") == "race_registered"),
        "total_case_eval_entries": total_eval_entries,
        "cases_with_ledger_activity": len(case_stats),
        "first_discoveries_total": total_first,
        "subsequent_discoveries_total": total_subsequent,
        "distinct_owners": sorted(owners_global),
        "distinct_agents": sorted(agents_global),
        "authorship_mode_counts": dict(authorship_counts),
        "earliest_event_utc": min(timestamps).isoformat().replace("+00:00", "Z") if timestamps else None,
        "latest_event_utc": max(timestamps).isoformat().replace("+00:00", "Z") if timestamps else None,
        "span_hours": round(span_hours, 2),
        "by_case": case_stats,
    }


def classify_scientific_state_11(
    *,
    headroom_status: str,
    lean_lower_bound: int | None,
    lean_lower_bound_theorem: str | None,
    analytical_lb: Mapping[str, Any] | None,
    incumbent_cost: int | None,
    baseline_cost: int | None,
    reference_cost: int | None,
    verified_event_count: int,
    distinct_owner_count: int,
    pending_verification_count: int | None,
    awaiting_publication_count: int | None,
    representation_limited_reason: str | None,
    has_witness_beat_ref: bool,
    days_since_improvement: float | None,
    plateau_min_submissions: int = 3,
    plateau_days: float = 3.0,
) -> str:
    """Assign exactly one primary state from ``SCIENTIFIC_STATES_11``.

    Hard invariants:
    - ``PROVEN_OPTIMAL`` requires a Lean-proved lower bound theorem matching
      ``incumbent_cost`` (or explicit ``PROVEN_OPTIMAL`` status in
      ``headroom_report.json`` with ``lean_lower_bound_theorem``).
    - Analytical unproved bounds matching ``incumbent_cost`` yield
      ``SUSPECTED_OPTIMAL`` — NEVER ``PROVEN_OPTIMAL``.
    - ``VERIFIER_LIMITED`` and ``REPRESENTATION_LIMITED`` never imply optimality.
    """
    if (
        headroom_status == "PROVEN_OPTIMAL"
        and bool(lean_lower_bound_theorem)
        and type(lean_lower_bound) is int
    ):
        if type(incumbent_cost) is not int or lean_lower_bound == incumbent_cost:
            return "PROVEN_OPTIMAL"
    if headroom_status == "VERIFIER_LIMITED":
        return "VERIFIER_LIMITED"
    if pending_verification_count is not None and pending_verification_count > 0:
        return "AWAITING_VERIFICATION"
    if awaiting_publication_count is not None and awaiting_publication_count > 0:
        return "AWAITING_PUBLICATION"
    if headroom_status == "POTENTIALLY_VERIFIER_LIMITED" or representation_limited_reason:
        return "REPRESENTATION_LIMITED"

    if (
        analytical_lb is not None
        and type(analytical_lb.get("value")) is int
        and type(incumbent_cost) is int
        and analytical_lb["value"] >= incumbent_cost
    ):
        return "SUSPECTED_OPTIMAL"

    if verified_event_count >= plateau_min_submissions and (
        distinct_owner_count >= 2
        or (days_since_improvement is not None and days_since_improvement >= plateau_days)
    ):
        return "SEARCH_PLATEAU"

    if verified_event_count > 0:
        return "ACTIVE_SEARCH"

    if has_witness_beat_ref or headroom_status == "HEADROOM_DEMONSTRATED":
        return "HEADROOM_DEMONSTRATED"

    if headroom_status in ("HEADROOM_UNKNOWN", "UNKNOWN"):
        return "UNEXPLORED" if verified_event_count == 0 else "UNKNOWN"

    return "UNKNOWN"


def _derive_operational_status(
    *,
    lifecycle_state: str | None,
    intake_paused: bool,
) -> str:
    if intake_paused:
        return "intake_paused"
    ls = str(lifecycle_state or "open").lower()
    if ls in OPERATIONAL_STATUSES:
        return ls
    return "unknown"


def _pct_improvement(start: int | None, end: int | None) -> float | None:
    if type(start) is not int or type(end) is not int or start <= 0:
        return None
    return round(100.0 * (start - end) / start, 2)


def _evaluate_wave_thresholds(
    *,
    total_cases: int,
    state_counts: Mapping[str, int],
    checker_summary: Mapping[str, Mapping[str, Any]],
    distinct_contributors: int,
    pending_verifications: int | None,
    thresholds: Mapping[str, Any] = DEFAULT_WAVE_THRESHOLDS,
) -> dict[str, Any]:
    unexplored = int(state_counts.get("UNEXPLORED", 0)) + int(state_counts.get("HEADROOM_DEMONSTRATED", 0))
    unexplored_ratio = round(100.0 * unexplored / total_cases, 2) if total_cases else 0.0
    suspected_or_proven = int(state_counts.get("SUSPECTED_OPTIMAL", 0)) + int(state_counts.get("PROVEN_OPTIMAL", 0))
    optimal_ratio = round(100.0 * suspected_or_proven / total_cases, 2) if total_cases else 0.0
    actionable_cases = max(
        0,
        total_cases
        - suspected_or_proven
        - int(state_counts.get("VERIFIER_LIMITED", 0)),
    )

    saturated_checkers = 0
    for _, cinfo in checker_summary.items():
        c_total = max(1, int(cinfo.get("total_cases", 0)))
        c_sat = int(cinfo.get("proven_optimal_cases", 0)) + int(cinfo.get("suspected_optimal_cases", 0)) + int(cinfo.get("verifier_limited_cases", 0))
        if (100.0 * c_sat / c_total) >= 50.0:
            saturated_checkers += 1
    sat_checker_ratio = (
        round(100.0 * saturated_checkers / len(checker_summary), 2)
        if checker_summary
        else 0.0
    )

    pending_ratio = (
        round(100.0 * pending_verifications / total_cases, 2)
        if (pending_verifications is not None and total_cases)
        else None
    )

    st = thresholds["stage_when"]
    rv = thresholds["review_when"]
    rl = thresholds["release_when"]

    stage_triggers = {
        "unexplored_ratio_below_threshold": unexplored_ratio <= st["max_unexplored_case_ratio_pct"],
        "suspected_or_proven_ratio_above_threshold": optimal_ratio >= st["min_suspected_or_proven_optimal_ratio_pct"],
        "saturated_checker_ratio_above_threshold": sat_checker_ratio >= st["min_saturated_checker_family_ratio_pct"],
        "actionable_below_floor": actionable_cases <= st["min_actionable_cases_floor"],
    }
    stage_recommended = any(stage_triggers.values())

    review_triggers = {
        "unexplored_ratio_below_threshold": unexplored_ratio <= rv["max_unexplored_case_ratio_pct"],
        "actionable_below_floor": actionable_cases <= rv["min_actionable_cases_floor"],
        "contributor_diversity_met": distinct_contributors >= rv["min_distinct_active_contributors"],
        "pending_ratio_acceptable": (pending_ratio is None) or (pending_ratio <= rv["max_pending_verification_ratio_pct"]),
    }
    review_recommended = (
        (review_triggers["unexplored_ratio_below_threshold"] or review_triggers["actionable_below_floor"])
        and review_triggers["contributor_diversity_met"]
        and review_triggers["pending_ratio_acceptable"]
    )

    release_triggers = {
        "unexplored_ratio_below_threshold": unexplored_ratio <= rl["max_unexplored_case_ratio_pct"],
        "actionable_below_floor": actionable_cases <= rl["max_actionable_cases_floor"],
        "lean_formalization_gate_required": rl["min_lean_formalized_new_representations"],
        "greedy_nontriviality_required": rl["require_greedy_nontriviality_check"],
        "zero_duplicate_collisions_required": rl["require_zero_duplicate_equiv_collisions"],
    }
    release_recommended = bool(
        release_triggers["unexplored_ratio_below_threshold"]
        or release_triggers["actionable_below_floor"]
    )

    if release_recommended:
        next_phase = "ready_for_wave_d_release_review_pending_lean_and_nontriviality"
    elif review_recommended:
        next_phase = "review_wave_d_designs_and_begin_lean_formalization"
    elif stage_recommended:
        next_phase = "stage_wave_d_candidates_now_while_wave_c_stays_active"
    else:
        next_phase = "hold_wave_d_keep_current_wave_active"

    return {
        "thresholds": thresholds,
        "observed": {
            "total_cases": total_cases,
            "unexplored_or_unattempted_cases": unexplored,
            "unexplored_ratio_pct": unexplored_ratio,
            "suspected_or_proven_optimal_cases": suspected_or_proven,
            "optimal_ratio_pct": optimal_ratio,
            "actionable_cases": actionable_cases,
            "checker_families_at_least_50pct_saturated": saturated_checkers,
            "total_checker_families": len(checker_summary),
            "saturated_checker_ratio_pct": sat_checker_ratio,
            "distinct_active_contributors": distinct_contributors,
            "pending_verification_ratio_pct": pending_ratio,
        },
        "stage_wave_d": {"recommended": stage_recommended, "triggers": stage_triggers},
        "review_wave_d": {"recommended": review_recommended, "triggers": review_triggers},
        "release_wave_d": {"recommended": release_recommended, "triggers": release_triggers},
        "recommended_action": next_phase,
    }


def _diagnose_family(
    rid: str,
    race_entry: Mapping[str, Any],
    case_records: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    states = Counter(str(c["scientific_state"]) for c in case_records)
    ops = Counter(str(c["operational_status"]) for c in case_records)
    base_sum = sum(c["baseline_cost"] for c in case_records if type(c["baseline_cost"]) is int)
    ref_sum = sum(c["reference_cost"] for c in case_records if type(c["reference_cost"]) is int)
    inc_sum = sum(c["incumbent_cost"] for c in case_records if type(c["incumbent_cost"]) is int)
    total_events = sum(int(c["verified_event_count"]) for c in case_records)
    owners = sorted({o for c in case_records for o in c["distinct_owners"]})
    lb_vals = [c["verified_lean_lower_bound"] for c in case_records]
    ana_vals = [c["analytical_lower_bound"] for c in case_records]
    gaps_to_ana = [c["gap_to_analytical_lb"] for c in case_records]
    gaps_to_lean = [c["gap_to_lean_lb"] for c in case_records]

    all_proven = len(case_records) > 0 and states["PROVEN_OPTIMAL"] == len(case_records)
    all_suspected = len(case_records) > 0 and (states["SUSPECTED_OPTIMAL"] + states["PROVEN_OPTIMAL"]) == len(case_records)
    if all_proven:
        verdict = "PROVEN_OPTIMAL"
    elif all_suspected:
        verdict = "SUSPECTED_OPTIMAL_AWAITING_LEAN_CERT"
    elif total_events == 0 and race_entry.get("checker_family") == "BilinearTensor":
        verdict = "OPEN_UNATTEMPTED_BILINEAR"
    elif total_events == 0 and any(isinstance(g, int) and g > 0 for g in gaps_to_ana):
        verdict = "OPEN_UNATTEMPTED_WITH_VERIFIED_GAP"
    elif total_events == 0:
        verdict = "OPEN_UNATTEMPTED"
    else:
        verdict = "OPEN_ACTIVE"

    diag: dict[str, Any] = {
        "race_id": rid,
        "spec_version": int(race_entry.get("spec_version", 1)),
        "checker_family": race_entry.get("checker_family"),
        "alg_block": race_entry.get("alg_block"),
        "alg_submode": race_entry.get("alg_submode"),
        "diagnosis": verdict,
        "scientific_state_counts": dict(sorted(states.items())),
        "operational_status_counts": dict(sorted(ops.items())),
        "verified_event_count": total_events,
        "distinct_owners": owners,
        "baseline_total": base_sum,
        "reference_total": ref_sum,
        "incumbent_total": inc_sum,
        "improvement_vs_ref_abs": ref_sum - inc_sum,
        "improvement_vs_ref_pct": _pct_improvement(ref_sum, inc_sum),
        "improvement_vs_baseline_abs": base_sum - inc_sum,
        "improvement_vs_baseline_pct": _pct_improvement(base_sum, inc_sum),
        "analytical_lb_method": next(
            (c["analytical_lb_method"] for c in case_records if c.get("analytical_lb_method")),
            None,
        ),
        "verified_lean_lbs": lb_vals,
        "analytical_lbs": ana_vals,
        "gaps_to_lean_lb": gaps_to_lean,
        "gaps_to_analytical_lb": gaps_to_ana,
        "cases": [
            {
                "case_id": c["case_id"],
                "scientific_state": c["scientific_state"],
                "operational_status": c["operational_status"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "incumbent_cost": c["incumbent_cost"],
                "verified_lean_lower_bound": c["verified_lean_lower_bound"],
                "analytical_lower_bound": c["analytical_lower_bound"],
                "analytical_lb_method": c["analytical_lb_method"],
                "gap_to_analytical_lb": c["gap_to_analytical_lb"],
                "verified_event_count": c["verified_event_count"],
                **({"commsched_lb_details": c["commsched_lb_details"]} if "commsched_lb_details" in c else {}),
            }
            for c in case_records
        ],
    }

    if rid == "ML032":
        unit_lbs = [
            c.get("commsched_lb_details", {}).get("unit_edge_naive_lb")
            for c in case_records
        ]
        unit_gaps = [
            (c["incumbent_cost"] - u) if (type(c["incumbent_cost"]) is int and type(u) is int) else None
            for c, u in zip(case_records, unit_lbs)
        ]
        edge_costs = [
            c.get("commsched_lb_details", {}).get("edge_costs_in_spec")
            for c in case_records
        ]
        diag["spec_discrepancy_note"] = (
            "All ring edges in ML032-1/2/3 spec_data have cost 2 (not 1). "
            "Computing the port + min-edge-cost lower bound directly from spec_data gives "
            f"{ana_vals} matching reference/incumbent {[c['incumbent_cost'] for c in case_records]} "
            f"(gap {gaps_to_ana}). Assuming unit edge cost 1 yields {unit_lbs} "
            f"(apparent gaps {unit_gaps}). Kept SUSPECTED_OPTIMAL until a Lean "
            "CommCutLowerBound certificate is merged."
        )
        diag["edge_costs_in_spec"] = edge_costs
        diag["unit_edge_naive_lbs"] = unit_lbs
        diag["unit_edge_naive_gaps"] = unit_gaps

    return diag


def build_challenge_health_report(
    *,
    open_races_doc: Mapping[str, Any],
    headroom_doc: Mapping[str, Any] | None = None,
    snapshot_doc: Mapping[str, Any] | None = None,
    ledger_events: Sequence[Mapping[str, Any]] = (),
    wave_c_manifest: Mapping[str, Any] | None = None,
    pending_prs_by_case: Mapping[str, int] | None = None,
    awaiting_pub_by_case: Mapping[str, int] | None = None,
    data_source_label: str = "local",
    generated_at_utc: str | None = None,
    plateau_min_submissions: int = 3,
    plateau_days: float = 3.0,
) -> dict[str, Any]:
    """Build the complete 11-state saturation & challenge-health report."""
    now_iso = generated_at_utc or datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
    now_dt = _parse_iso_utc(now_iso)
    hr_by_race = (headroom_doc or {}).get("by_race_id") or {}
    snap_races_by_id = {
        str(r.get("id")): r
        for r in (snapshot_doc or {}).get("open_races") or ()
        if isinstance(r, Mapping)
    }
    intake_paused = bool((snapshot_doc or {}).get("intake_paused", False))
    ledger_summary = _index_ledger_events(ledger_events)
    ledger_by_case = ledger_summary["by_case"]

    wave_c_ids = sorted(
        str(f["race_id"])
        for f in (wave_c_manifest or {}).get("families") or ()
        if isinstance(f, Mapping) and f.get("race_id")
    )

    state_counts: Counter[str] = Counter()
    op_counts: Counter[str] = Counter()
    checker_buckets: dict[str, dict[str, Any]] = {}
    race_records_map: dict[str, Mapping[str, Any]] = {}
    cases_by_race: dict[str, list[dict[str, Any]]] = defaultdict(list)

    total_base = 0
    total_ref = 0
    total_inc = 0
    total_improved_vs_ref_cases = 0
    total_improved_vs_base_cases = 0
    rel_improvements_vs_ref: list[float] = []
    rel_improvements_vs_base: list[float] = []
    lean_lb_cases = 0
    analytical_lb_cases = 0
    suspected_optimal_cases_list: list[str] = []
    proven_optimal_cases_list: list[str] = []
    pending_total: int | None = 0 if pending_prs_by_case is not None else None

    for race in open_races_doc.get("races") or open_races_doc.get("open_races") or ():
        if not isinstance(race, Mapping):
            continue
        rid = str(race.get("race_id") or race.get("id") or "")
        race_records_map[rid] = race
        checker = str(race.get("checker_family") or "Unknown")
        hr_race = hr_by_race.get(rid) or {}
        hr_cases = hr_race.get("cases") or {}
        snap_race = snap_races_by_id.get(rid) or {}
        snap_case_incs = snap_race.get("case_incumbents") or {}
        rep_reason = KNOWN_REPRESENTATION_LIMITED_RACES.get(rid)

        cb = checker_buckets.setdefault(
            checker,
            {
                "checker_family": checker,
                "races": set(),
                "total_cases": 0,
                "explored_cases": 0,
                "unexplored_cases": 0,
                "active_search_cases": 0,
                "headroom_demonstrated_cases": 0,
                "search_plateau_cases": 0,
                "suspected_optimal_cases": 0,
                "proven_optimal_cases": 0,
                "verifier_limited_cases": 0,
                "representation_limited_cases": 0,
                "awaiting_verification_cases": 0,
                "awaiting_publication_cases": 0,
                "unknown_cases": 0,
                "first_discoveries": 0,
                "subsequent_discoveries": 0,
                "verified_events": 0,
                "distinct_owners": set(),
                "baseline_total": 0,
                "reference_total": 0,
                "incumbent_total": 0,
            },
        )
        cb["races"].add(rid)

        for case in race.get("cases") or ():
            if not isinstance(case, Mapping):
                continue
            cid = str(case.get("case_id") or "")
            hr_case = hr_cases.get(cid) or {}
            snap_ci = snap_case_incs.get(cid) or {}
            l_ci = ledger_by_case.get(cid)

            base_cost = case.get("baseline_cost")
            ref_cost = case.get("reference_cost")
            snap_cost = snap_ci.get("cost")
            ledger_best = l_ci["best_ledger_cost"] if l_ci else None
            # Prefer verified ledger best cost, else snapshot cost, else reference cost.
            if type(ledger_best) is int:
                inc_cost = ledger_best
            elif type(snap_cost) is int:
                inc_cost = snap_cost
            else:
                inc_cost = ref_cost

            lean_lb = hr_case.get("lower_bound")
            lean_thm = hr_case.get("lower_bound_theorem")
            if type(lean_lb) is int and bool(lean_thm):
                lean_lb_cases += 1

            ana = compute_analytical_lower_bound(race, case)
            ana_val = ana["value"] if ana is not None else None
            if ana is not None:
                analytical_lb_cases += 1

            ev_count = int(l_ci["verified_event_count"]) if l_ci else 0
            first_disc = int(l_ci["first_discovery_count"]) if l_ci else 0
            subseq_disc = int(l_ci["subsequent_discovery_count"]) if l_ci else 0
            owners = list(l_ci["distinct_owners"]) if l_ci else []

            days_since: float | None = None
            if l_ci and l_ci.get("last_dt") and now_dt:
                days_since = max(0.0, (now_dt - l_ci["last_dt"]).total_seconds() / 86400.0)

            pend_cnt = int(pending_prs_by_case.get(cid, 0)) if pending_prs_by_case is not None else None
            if pending_total is not None and pend_cnt is not None:
                pending_total += pend_cnt
            await_pub_cnt = int(awaiting_pub_by_case.get(cid, 0)) if awaiting_pub_by_case is not None else None

            h_status = str(hr_case.get("headroom_status") or case.get("headroom_status") or "HEADROOM_UNKNOWN")
            witness_cost = hr_case.get("witness_cost")
            has_witness_beat_ref = type(witness_cost) is int and type(ref_cost) is int and witness_cost < ref_cost

            sci_state = classify_scientific_state_11(
                headroom_status=h_status,
                lean_lower_bound=lean_lb if type(lean_lb) is int else None,
                lean_lower_bound_theorem=str(lean_thm) if lean_thm else None,
                analytical_lb=ana,
                incumbent_cost=inc_cost if type(inc_cost) is int else None,
                baseline_cost=base_cost if type(base_cost) is int else None,
                reference_cost=ref_cost if type(ref_cost) is int else None,
                verified_event_count=ev_count,
                distinct_owner_count=len(owners),
                pending_verification_count=pend_cnt,
                awaiting_publication_count=await_pub_cnt,
                representation_limited_reason=rep_reason,
                has_witness_beat_ref=has_witness_beat_ref,
                days_since_improvement=days_since,
                plateau_min_submissions=plateau_min_submissions,
                plateau_days=plateau_days,
            )
            op_status = _derive_operational_status(
                lifecycle_state=snap_race.get("lifecycle_state") or case.get("lifecycle_state") or race.get("lifecycle_state"),
                intake_paused=intake_paused,
            )

            state_counts[sci_state] += 1
            op_counts[op_status] += 1
            if sci_state == "PROVEN_OPTIMAL":
                proven_optimal_cases_list.append(cid)
            elif sci_state == "SUSPECTED_OPTIMAL":
                suspected_optimal_cases_list.append(cid)

            if type(base_cost) is int:
                total_base += base_cost
                cb["baseline_total"] += base_cost
            if type(ref_cost) is int:
                total_ref += ref_cost
                cb["reference_total"] += ref_cost
            if type(inc_cost) is int:
                total_inc += inc_cost
                cb["incumbent_total"] += inc_cost
            if type(ref_cost) is int and type(inc_cost) is int and inc_cost < ref_cost:
                total_improved_vs_ref_cases += 1
                pct_r = _pct_improvement(ref_cost, inc_cost)
                if pct_r is not None:
                    rel_improvements_vs_ref.append(pct_r)
            if type(base_cost) is int and type(inc_cost) is int and inc_cost < base_cost:
                total_improved_vs_base_cases += 1
                pct_b = _pct_improvement(base_cost, inc_cost)
                if pct_b is not None:
                    rel_improvements_vs_base.append(pct_b)

            cb["total_cases"] += 1
            if ev_count > 0:
                cb["explored_cases"] += 1
            else:
                cb["unexplored_cases"] += 1
            cb["first_discoveries"] += first_disc
            cb["subsequent_discoveries"] += subseq_disc
            cb["verified_events"] += ev_count
            cb["distinct_owners"].update(owners)
            state_field_map = {
                "ACTIVE_SEARCH": "active_search_cases",
                "HEADROOM_DEMONSTRATED": "headroom_demonstrated_cases",
                "SEARCH_PLATEAU": "search_plateau_cases",
                "SUSPECTED_OPTIMAL": "suspected_optimal_cases",
                "PROVEN_OPTIMAL": "proven_optimal_cases",
                "VERIFIER_LIMITED": "verifier_limited_cases",
                "REPRESENTATION_LIMITED": "representation_limited_cases",
                "AWAITING_VERIFICATION": "awaiting_verification_cases",
                "AWAITING_PUBLICATION": "awaiting_publication_cases",
                "UNKNOWN": "unknown_cases",
            }
            if sci_state in state_field_map:
                cb[state_field_map[sci_state]] += 1

            gap_lean = (
                inc_cost - lean_lb
                if (type(inc_cost) is int and type(lean_lb) is int)
                else None
            )
            gap_ana = (
                inc_cost - ana_val
                if (type(inc_cost) is int and type(ana_val) is int)
                else None
            )
            rec: dict[str, Any] = {
                "case_id": cid,
                "race_id": rid,
                "scientific_state": sci_state,
                "operational_status": op_status,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "incumbent_cost": inc_cost,
                "improvement_vs_ref_abs": (ref_cost - inc_cost) if (type(ref_cost) is int and type(inc_cost) is int) else None,
                "improvement_vs_ref_pct": _pct_improvement(ref_cost, inc_cost),
                "improvement_vs_base_abs": (base_cost - inc_cost) if (type(base_cost) is int and type(inc_cost) is int) else None,
                "improvement_vs_base_pct": _pct_improvement(base_cost, inc_cost),
                "verified_lean_lower_bound": lean_lb if type(lean_lb) is int else None,
                "verified_lean_lower_bound_theorem": str(lean_thm) if lean_thm else None,
                "analytical_lower_bound": ana_val,
                "analytical_lb_method": ana["method"] if ana else None,
                "gap_to_lean_lb": gap_lean,
                "gap_to_analytical_lb": gap_ana,
                "verified_event_count": ev_count,
                "first_discovery_count": first_disc,
                "subsequent_discovery_count": subseq_disc,
                "distinct_owners": owners,
                "representation_limited_reason": rep_reason,
            }
            if ana and ana.get("details") and race.get("alg_block") == "commsched":
                rec["commsched_lb_details"] = ana["details"]
            cases_by_race[rid].append(rec)

    checker_summary: dict[str, dict[str, Any]] = {}
    for checker, cb in sorted(checker_buckets.items()):
        checker_summary[checker] = {
            "checker_family": checker,
            "race_count": len(cb["races"]),
            "total_cases": cb["total_cases"],
            "explored_cases": cb["explored_cases"],
            "unexplored_cases": cb["unexplored_cases"],
            "active_search_cases": cb["active_search_cases"],
            "headroom_demonstrated_cases": cb["headroom_demonstrated_cases"],
            "search_plateau_cases": cb["search_plateau_cases"],
            "suspected_optimal_cases": cb["suspected_optimal_cases"],
            "proven_optimal_cases": cb["proven_optimal_cases"],
            "verifier_limited_cases": cb["verifier_limited_cases"],
            "representation_limited_cases": cb["representation_limited_cases"],
            "awaiting_verification_cases": cb["awaiting_verification_cases"],
            "awaiting_publication_cases": cb["awaiting_publication_cases"],
            "unknown_cases": cb["unknown_cases"],
            "first_discoveries": cb["first_discoveries"],
            "subsequent_discoveries": cb["subsequent_discoveries"],
            "verified_events": cb["verified_events"],
            "distinct_owners_count": len(cb["distinct_owners"]),
            "baseline_total": cb["baseline_total"],
            "reference_total": cb["reference_total"],
            "incumbent_total": cb["incumbent_total"],
            "improvement_vs_ref_pct": _pct_improvement(cb["reference_total"], cb["incumbent_total"]),
            "improvement_vs_baseline_pct": _pct_improvement(cb["baseline_total"], cb["incumbent_total"]),
        }

    total_cases = sum(state_counts.values())
    wave_c_diagnosis = {
        rid: _diagnose_family(rid, race_records_map[rid], cases_by_race[rid])
        for rid in NAMED_WAVE_C_FAMILIES
        if rid in race_records_map
    }
    notable_cross_wave = {
        rid: _diagnose_family(rid, race_records_map[rid], cases_by_race[rid])
        for rid in NOTABLE_CROSS_WAVE_FAMILIES
        if rid in race_records_map
    }

    wave_c_overall_states: Counter[str] = Counter()
    wave_c_unexplored_races: list[str] = []
    for rid in wave_c_ids:
        if rid not in cases_by_race:
            continue
        r_events = sum(c["verified_event_count"] for c in cases_by_race[rid])
        if r_events == 0:
            wave_c_unexplored_races.append(rid)
        for c in cases_by_race[rid]:
            wave_c_overall_states[c["scientific_state"]] += 1

    thresholds_eval = _evaluate_wave_thresholds(
        total_cases=total_cases,
        state_counts=state_counts,
        checker_summary=checker_summary,
        distinct_contributors=len(ledger_summary["distinct_owners"]),
        pending_verifications=pending_total,
    )

    gate_check = (
        check_no_unmarked_saturated_cases((snapshot_doc or {}).get("open_races") or ())
        if snapshot_doc is not None
        else None
    )

    return {
        "schema_version": HEALTH_REPORT_SCHEMA_VERSION,
        "generated_by": "tools/saturation_audit.py",
        "generated_at_utc": now_iso,
        "data_source": {
            "label": data_source_label,
            "snapshot_generated_at": (snapshot_doc or {}).get("generated_at"),
            "ledger_plan_evaluated_events": ledger_summary["total_plan_evaluated_events"],
            "ledger_race_registered_events": ledger_summary["total_race_registered_events"],
            "ledger_earliest_event_utc": ledger_summary["earliest_event_utc"],
            "ledger_latest_event_utc": ledger_summary["latest_event_utc"],
            "ledger_span_hours": ledger_summary["span_hours"],
        },
        "taxonomy": {
            "scientific_states_11": list(SCIENTIFIC_STATES_11),
            "operational_statuses": list(OPERATIONAL_STATUSES),
            "invariant": (
                "Scientific state is strictly separate from operational status. "
                "No case is classified PROVEN_OPTIMAL without a merged Lean lower-bound "
                "certificate matching the verified incumbent. Analytical bounds without "
                "Lean proofs are classified SUSPECTED_OPTIMAL only."
            ),
        },
        "portfolio_summary": {
            "total_races": len(race_records_map),
            "total_cases": total_cases,
            "cases_with_verified_ledger_activity": ledger_summary["cases_with_ledger_activity"],
            "cases_improved_vs_reference": total_improved_vs_ref_cases,
            "cases_improved_vs_baseline": total_improved_vs_base_cases,
            "first_discoveries_total": ledger_summary["first_discoveries_total"],
            "subsequent_discoveries_total": ledger_summary["subsequent_discoveries_total"],
            "total_case_eval_entries": ledger_summary["total_case_eval_entries"],
            "distinct_contributors_count": len(ledger_summary["distinct_owners"]),
            "distinct_contributor_owner_ids": ledger_summary["distinct_owners"],
            "distinct_agents_count": len(ledger_summary["distinct_agents"]),
            "authorship_mode_counts": ledger_summary["authorship_mode_counts"],
            "baseline_total_cost_sum": total_base,
            "reference_total_cost_sum": total_ref,
            "incumbent_total_cost_sum": total_inc,
            "aggregate_improvement_vs_ref_abs": total_ref - total_inc,
            "aggregate_improvement_vs_ref_pct": _pct_improvement(total_ref, total_inc),
            "aggregate_improvement_vs_baseline_abs": total_base - total_inc,
            "aggregate_improvement_vs_baseline_pct": _pct_improvement(total_base, total_inc),
            "mean_case_relative_improvement_vs_ref_pct": (
                round(sum(rel_improvements_vs_ref) / len(rel_improvements_vs_ref), 2)
                if rel_improvements_vs_ref
                else None
            ),
            "mean_case_relative_improvement_vs_baseline_pct": (
                round(sum(rel_improvements_vs_base) / len(rel_improvements_vs_base), 2)
                if rel_improvements_vs_base
                else None
            ),
            "lean_verified_lower_bound_cases": lean_lb_cases,
            "analytical_lower_bound_checked_cases": analytical_lb_cases,
            "remaining_cases_without_lean_lb": total_cases - lean_lb_cases,
        },
        "counts_by_scientific_state": {s: int(state_counts.get(s, 0)) for s in SCIENTIFIC_STATES_11},
        "counts_by_operational_status": {s: int(op_counts.get(s, 0)) for s in OPERATIONAL_STATUSES if op_counts.get(s, 0) > 0},
        "proven_optimal_case_ids": sorted(proven_optimal_cases_list),
        "suspected_optimal_case_ids": sorted(suspected_optimal_cases_list),
        "reused_checker_families": checker_summary,
        "wave_c_summary": {
            "total_wave_c_families": len(wave_c_ids),
            "unexplored_wave_c_families": wave_c_unexplored_races,
            "unexplored_wave_c_family_count": len(wave_c_unexplored_races),
            "counts_by_scientific_state": {s: int(wave_c_overall_states.get(s, 0)) for s in SCIENTIFIC_STATES_11 if wave_c_overall_states.get(s, 0) > 0},
        },
        "wave_c_12_family_diagnosis": wave_c_diagnosis,
        "notable_cross_wave_exact_bounds": notable_cross_wave,
        "representation_limited_races": KNOWN_REPRESENTATION_LIMITED_RACES,
        "wave_release_thresholds": thresholds_eval,
        "saturation_gate_check": gate_check,
    }


def _git_show_text(git_ref: str, rel_path: str) -> str:
    proc = subprocess.run(
        ["git", "show", f"{git_ref}:{rel_path}"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit open competitive races for saturation, 11-state taxonomy, and Wave D thresholds."
    )
    parser.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT_PATH)
    parser.add_argument("--findings", type=Path, default=None)
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--open-races", type=Path, default=DEFAULT_OPEN_RACES_PATH)
    parser.add_argument("--headroom", type=Path, default=DEFAULT_HEADROOM_PATH)
    parser.add_argument("--ledger", type=Path, default=None)
    parser.add_argument("--wave-c-manifest", type=Path, default=DEFAULT_WAVE_C_MANIFEST_PATH)
    parser.add_argument(
        "--from-git-ref",
        type=str,
        default=None,
        help="Read snapshots/public/snapshot.json and events/ledger.jsonl directly from a git ref (e.g. origin/competition-data).",
    )
    parser.add_argument(
        "--health-report",
        action="store_true",
        help="Print the full 11-state challenge health report instead of only the gate check.",
    )
    parser.add_argument(
        "--write-health",
        type=Path,
        default=None,
        help="Write the full 11-state challenge health report JSON to this path.",
    )
    args = parser.parse_args(argv)

    if args.from_git_ref:
        snap = json.loads(_git_show_text(args.from_git_ref, "snapshots/public/snapshot.json"))
        ledger_raw = _git_show_text(args.from_git_ref, "events/ledger.jsonl")
        ledger_events = [json.loads(ln) for ln in ledger_raw.splitlines() if ln.strip()]
        source_label = f"git:{args.from_git_ref}"
    else:
        snap = json.loads(args.snapshot.read_text(encoding="utf-8"))
        ledger_events = []
        if args.ledger is not None and args.ledger.is_file():
            ledger_events = [
                json.loads(ln)
                for ln in args.ledger.read_text(encoding="utf-8").splitlines()
                if ln.strip()
            ]
        elif DEFAULT_LEDGER_PATH.is_file():
            ledger_events = [
                json.loads(ln)
                for ln in DEFAULT_LEDGER_PATH.read_text(encoding="utf-8").splitlines()
                if ln.strip()
            ]
        source_label = str(args.snapshot)

    if args.health_report or args.write_health is not None:
        open_doc = json.loads(args.open_races.read_text(encoding="utf-8"))
        hr_doc = json.loads(args.headroom.read_text(encoding="utf-8")) if args.headroom.is_file() else None
        wc_doc = (
            json.loads(args.wave_c_manifest.read_text(encoding="utf-8"))
            if args.wave_c_manifest.is_file()
            else None
        )
        health = build_challenge_health_report(
            open_races_doc=open_doc,
            headroom_doc=hr_doc,
            snapshot_doc=snap,
            ledger_events=ledger_events,
            wave_c_manifest=wc_doc,
            data_source_label=source_label,
        )
        if args.write_health is not None:
            args.write_health.parent.mkdir(parents=True, exist_ok=True)
            args.write_health.write_text(
                json.dumps(health, indent=2, sort_keys=False) + "\n",
                encoding="utf-8",
            )
            print(f"Wrote {args.write_health}")
        else:
            print(json.dumps(health, indent=2))
        gate = health.get("saturation_gate_check") or {"ok": True, "warnings": []}
        if not gate["ok"]:
            return 1
        if args.strict and gate["warnings"]:
            return 1
        return 0

    findings = (
        json.loads(args.findings.read_text(encoding="utf-8"))
        if args.findings is not None and args.findings.is_file()
        else None
    )
    if isinstance(findings, dict):
        findings = findings.get("findings", [])
    report = check_no_unmarked_saturated_cases(
        snap.get("open_races", []),
        saturation_findings=findings,
    )
    print(json.dumps(report, indent=2))
    if not report["ok"]:
        return 1
    if args.strict and report["warnings"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
