#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Staging-ONLY automatic challenge replenishment engine.

Reads `saturation_registry.json` and `equivalence_registry.json`, detects
replenishment triggers (formally closed, search plateau, verifier-limited, or
difficulty-tier shortage), generates harder successor candidates into isolated
`challenges/staged_successors/`, and performs canonical non-duplication checks.

Hard safety invariant:
- NEVER modifies `challenges/open_races.json`, any active `challenges/<ID>/`
  package, `events/ledger.jsonl`, or any public snapshot.
- `auto_activated` is strictly `False`. Human + Lean review gates activation.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import json
import math
from pathlib import Path
from typing import Any, Mapping, Sequence

from .challenge_generator import (
    GENERATOR_REGISTRY,
    GeneratedChallengePackage,
    generate_h07_v2_successor,
    write_generated_package,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_STAGING_DIR = REPO_ROOT / "challenges" / "staged_successors"
DEFAULT_SATURATION_PATH = REPO_ROOT / "challenges" / "saturation_registry.json"
DEFAULT_EQUIVALENCE_PATH = REPO_ROOT / "challenges" / "equivalence_registry.json"
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_HEADROOM_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"

_FAMILY_TO_GENERATOR: dict[str, str] = {
    "ArithmeticCircuit": "BilinearArithGenerator",
    "BitwiseCircuit": "BitwiseSynthesisGenerator",
    "MemorySchedule": "MemoryPebblingGenerator",
    "PermutationCache": "PermutationCacheGenerator",
    "TropicalCircuit": "TropicalCircuitGenerator",
    "CommunicationSchedule": "CommScheduleGenerator",
}


def _resolve_generator_name(checker_family: str, alg_submode: str = "") -> str | None:
    if checker_family == "ArithmeticCircuit" and alg_submode == "linear":
        return "LinearTransformGenerator"
    return _FAMILY_TO_GENERATOR.get(checker_family)


def _package_fingerprint(pkg: GeneratedChallengePackage) -> str:
    payload = [
        {"alg_block": pkg.alg_block, "alg_submode": pkg.alg_submode, "spec_data": c.spec_data}
        for c in pkg.cases
    ]
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()


def _max_case_tier(
    row: Mapping[str, Any],
    cases_map: Mapping[str, Any] | None,
) -> int:
    explicit = row.get("difficulty_tier")
    if isinstance(explicit, int) and explicit > 0:
        return explicit
    if isinstance(cases_map, Mapping):
        tiers: list[int] = []
        for cid in row.get("case_ids") or []:
            c_row = cases_map.get(str(cid))
            if isinstance(c_row, Mapping):
                t = c_row.get("difficulty_tier")
                if isinstance(t, int) and t > 0:
                    tiers.append(t)
        if tiers:
            return max(tiers)
    return 2


def detect_replenishment_triggers(
    saturation_registry: Mapping[str, Any] | None,
    *,
    min_tier1_cases: int = 6,
    min_tier34_cases: int = 12,
) -> list[dict[str, Any]]:
    """Identify closed, plateaued, verifier-limited, or tier-shortage replenishment triggers."""
    triggers: list[dict[str, Any]] = []
    if not isinstance(saturation_registry, Mapping):
        return triggers

    races = saturation_registry.get("races") or saturation_registry.get("by_race_id") or {}
    cases_map = saturation_registry.get("cases") if isinstance(saturation_registry.get("cases"), Mapping) else None
    items = races.values() if isinstance(races, Mapping) else (races if isinstance(races, list) else [])

    for row in items:
        if not isinstance(row, Mapping):
            continue
        rid = str(row.get("race_id") or "").strip().upper()
        if not rid:
            continue
        flags = set(str(f) for f in (row.get("status_flags") or row.get("saturation_flags") or []))
        status = str(row.get("headroom_status") or row.get("status") or "")
        if status:
            flags.add(status)
        checker_family = str(row.get("checker_family") or "ArithmeticCircuit")
        alg_submode = str(row.get("alg_submode") or "")
        base_tier = _max_case_tier(row, cases_map)
        spec_ver = int(row.get("spec_version") or 1)
        if "PROVEN_OPTIMAL" in flags and "OPEN" not in flags:
            triggers.append(
                {
                    "reason": "formally_closed",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, base_tier + 1),
                }
            )
        elif "VERIFIER_LIMITED" in flags:
            triggers.append(
                {
                    "reason": "verifier_limited",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, max(base_tier, 3) + 1),
                }
            )
        elif "SEARCH_PLATEAU" in flags:
            triggers.append(
                {
                    "reason": "search_plateau",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, base_tier + 1),
                }
            )

    tier_dist = (
        (saturation_registry.get("inventory_health") or {}).get("tier_distribution")
        or saturation_registry.get("tier_distribution")
        or {}
    )
    if isinstance(tier_dist, Mapping):
        t1 = int(tier_dist.get("1", tier_dist.get("tier_1", 0)) or 0)
        t34 = int(tier_dist.get("3", tier_dist.get("tier_3", 0)) or 0) + int(
            tier_dist.get("4", tier_dist.get("tier_4", 0)) or 0
        )
        if t1 < min_tier1_cases:
            triggers.append(
                {
                    "reason": "tier_1_shortage",
                    "race_id": "GEN_T1",
                    "checker_family": "BitwiseCircuit",
                    "alg_submode": "total",
                    "spec_version": 0,
                    "target_tier": 1,
                }
            )
        if t34 < min_tier34_cases:
            triggers.append(
                {
                    "reason": "tier_3_4_shortage",
                    "race_id": "GEN_T3",
                    "checker_family": "ArithmeticCircuit",
                    "alg_submode": "arith",
                    "spec_version": 0,
                    "target_tier": 3,
                }
            )
    return triggers


def _collect_existing_fingerprints(
    equivalence_registry: Mapping[str, Any] | None,
) -> set[str]:
    fps: set[str] = set()
    if not isinstance(equivalence_registry, Mapping):
        return fps
    for grp in equivalence_registry.get("equivalence_groups") or []:
        if not isinstance(grp, Mapping):
            continue
        for key in ("fingerprint", "canonical_core_sha256"):
            if grp.get(key):
                fps.add(str(grp[key]))
        for member in grp.get("members") or []:
            if isinstance(member, Mapping):
                for mkey in ("core_sha256", "full_sha256"):
                    if member.get(mkey):
                        fps.add(str(member[mkey]))
    for fp_map_key in ("case_fingerprints", "fingerprints"):
        raw = equivalence_registry.get(fp_map_key)
        if isinstance(raw, Mapping):
            for v in raw.values():
                if isinstance(v, str):
                    fps.add(v)
                elif isinstance(v, Mapping) and v.get("fingerprint"):
                    fps.add(str(v["fingerprint"]))
    return fps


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
    return dt if dt.tzinfo is not None else dt.replace(tzinfo=timezone.utc)


def load_ledger_events(ledger_path: Path = DEFAULT_LEDGER_PATH) -> list[dict[str, Any]]:
    """Read non-empty JSONL events from `events/ledger.jsonl` (empty list if absent)."""
    if not ledger_path.is_file():
        return []
    events: list[dict[str, Any]] = []
    for line in ledger_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            events.append(obj)
    return events


def compute_velocity_replenishment_scores(
    *,
    open_races: Mapping[str, Any],
    headroom_report: Mapping[str, Any] | None = None,
    ledger_events: Sequence[Mapping[str, Any]] = (),
    now_utc: str | None = None,
    recent_window_days: int = 14,
    target_reserve_per_family: int = 6,
) -> dict[str, Any]:
    """Score each checker family for velocity-aware rolling-reserve replenishment.

    Combines four signals derived honestly from `open_races.json`,
    `headroom_report.json`, and `events/ledger.jsonl` (never fabricating activity):
      1. `remaining_productive_search_opportunities`: assignable non-optimal open cases
         (`bot_eligible=True`, not `PROVEN_OPTIMAL` or `VERIFIER_LIMITED`).
      2. `recent_improvement_magnitude`: mean & cumulative strict relative cost
         reduction across verified non-fixture records in the recent window.
      3. `first_record_velocity`: rate of cases receiving their first verified
         community record per day within the recent window.
      4. `contributor_activity`: distinct active contributors and verified
         record submissions in the recent window.
    """
    races = list(open_races.get("races") or [])
    hr_by_race = (
        headroom_report.get("by_race_id")
        if isinstance(headroom_report, Mapping) and isinstance(headroom_report.get("by_race_id"), Mapping)
        else {}
    )

    # Determine reference timestamp honestly from explicit now_utc or latest ledger event.
    ref_dt = _parse_iso_utc(now_utc) if now_utc else None
    if ref_dt is None:
        ev_dts = [
            dt
            for ev in ledger_events
            if isinstance(ev, Mapping)
            for dt in (_parse_iso_utc(ev.get("recorded_at") or ev.get("created_at")),)
            if dt is not None
        ]
        ref_dt = max(ev_dts) if ev_dts else datetime(2027, 1, 2, 0, 0, 0, tzinfo=timezone.utc)
    window_days = max(1, int(recent_window_days))
    window_start = ref_dt - timedelta(days=window_days)

    race_to_family: dict[str, str] = {}
    case_baselines: dict[tuple[str, int, str], int] = {}
    family_stats: dict[str, dict[str, Any]] = {}

    for r in races:
        if not isinstance(r, Mapping):
            continue
        rid = str(r.get("race_id") or "").strip().upper()
        cf = str(r.get("checker_family") or "Unknown")
        sv = int(r.get("spec_version") or 1)
        if not rid:
            continue
        race_to_family[rid] = cf
        fs = family_stats.setdefault(
            cf,
            {
                "checker_family": cf,
                "total_races": 0,
                "active_open_races": 0,
                "optimal_races": 0,
                "total_cases": 0,
                "remaining_productive_cases": 0,
                "headroom_demonstrated_cases": 0,
                "headroom_unknown_cases": 0,
                "proven_optimal_cases": 0,
                "verifier_limited_cases": 0,
                "recent_verified_records": 0,
                "recent_first_records": 0,
                "recent_improvement_steps": [],
                "recent_contributors": set(),
            },
        )
        fs["total_races"] += 1
        hr_row = hr_by_race.get(rid) if isinstance(hr_by_race, Mapping) else None
        r_life = str((hr_row or r).get("lifecycle_state") or "open")
        if r_life == "optimal":
            fs["optimal_races"] += 1
        else:
            fs["active_open_races"] += 1

        hr_cases = (
            {str(c.get("case_id")): c for c in (hr_row.get("cases") or []) if isinstance(c, Mapping)}
            if isinstance(hr_row, Mapping)
            else {}
        )
        for c in r.get("cases") or []:
            if not isinstance(c, Mapping):
                continue
            cid = str(c.get("case_id") or "")
            if cid and isinstance(c.get("baseline_cost"), int) and int(c["baseline_cost"]) > 0:
                case_baselines[(rid, sv, cid)] = int(c["baseline_cost"])
            fs["total_cases"] += 1
            hc = hr_cases.get(cid) or c
            hs = str(hc.get("headroom_status") or c.get("headroom_status") or "HEADROOM_UNKNOWN")
            clife = str(hc.get("lifecycle_state") or c.get("lifecycle_state") or r_life)
            bot_el = bool(hc.get("bot_eligible", c.get("bot_eligible", clife != "optimal")))
            if hs == "PROVEN_OPTIMAL" or clife == "optimal":
                fs["proven_optimal_cases"] += 1
            elif hs == "VERIFIER_LIMITED":
                fs["verifier_limited_cases"] += 1
            elif bot_el:
                fs["remaining_productive_cases"] += 1
                if hs == "HEADROOM_DEMONSTRATED":
                    fs["headroom_demonstrated_cases"] += 1
                else:
                    fs["headroom_unknown_cases"] += 1

    # Replay non-fixture verified ledger records chronologically per (race_id, spec_version, case_id).
    best_by_case: dict[tuple[str, int, str], int] = {}
    first_seen_cases: set[tuple[str, int, str]] = set()
    sortable_events: list[tuple[datetime, int, Mapping[str, Any]]] = []
    for idx, ev in enumerate(ledger_events):
        if not isinstance(ev, Mapping) or ev.get("is_fixture") is True:
            continue
        if ev.get("type") != "plan_evaluated" or ev.get("proof_verified") is not True:
            continue
        dt = _parse_iso_utc(ev.get("recorded_at") or ev.get("created_at")) or ref_dt
        sortable_events.append((dt, idx, ev))
    sortable_events.sort(key=lambda item: (item[0], item[1]))

    for dt, _, ev in sortable_events:
        rid = str(ev.get("race_id") or "").strip().upper()
        cf = race_to_family.get(rid)
        if not cf or cf not in family_stats:
            continue
        fs = family_stats[cf]
        sv = int(ev.get("spec_version") or 1)
        cid = str(ev.get("case_id") or f"{rid}-1")
        cost = ev.get("work_cost")
        if not isinstance(cost, int) or cost < 0:
            continue
        key = (rid, sv, cid)
        prev_best = best_by_case.get(key, case_baselines.get(key))
        is_first = key not in first_seen_cases
        first_seen_cases.add(key)
        is_strict = prev_best is None or cost < prev_best
        if prev_best is None or cost < prev_best:
            best_by_case[key] = cost

        if window_start <= dt <= ref_dt:
            fs["recent_verified_records"] += 1
            if is_first:
                fs["recent_first_records"] += 1
            contrib = str(ev.get("owner_id") or ev.get("owner_handle") or ev.get("agent_id") or "").strip()
            if contrib:
                fs["recent_contributors"].add(contrib)
            if is_strict and prev_best is not None and prev_best > 0:
                rel_gain = max(0.0, min(1.0, (prev_best - cost) / float(prev_best)))
                fs["recent_improvement_steps"].append(rel_gain)

    base_reserve = max(1, int(target_reserve_per_family))
    ranked_families: list[dict[str, Any]] = []
    for cf, fs in sorted(family_stats.items()):
        remaining = int(fs["remaining_productive_cases"])
        total_c = max(1, int(fs["total_cases"]))
        closed_ratio = (fs["proven_optimal_cases"] + fs["verifier_limited_cases"]) / float(total_c)
        steps = fs["recent_improvement_steps"]
        mean_imp = round(sum(steps) / len(steps), 4) if steps else 0.0
        total_imp = round(sum(steps), 4)
        first_vel = round(fs["recent_first_records"] / float(window_days), 4)
        active_contribs = len(fs["recent_contributors"])
        recent_recs = int(fs["recent_verified_records"])

        # Rolling reserve expands when velocity/contributors are active, bounded at 2x base_reserve.
        velocity_boost = min(
            base_reserve,
            int(math.ceil(first_vel * window_days * 0.5 + active_contribs * 0.5)),
        )
        rolling_reserve_target = base_reserve + velocity_boost
        reserve_deficit = max(0, rolling_reserve_target - remaining)
        depletion_score = reserve_deficit / float(rolling_reserve_target)

        # Priority combines reserve depletion, closure fraction, contributor demand, first-record velocity, and improvement magnitude.
        priority_score = round(
            45.0 * depletion_score
            + 20.0 * closed_ratio
            + 15.0 * min(1.0, first_vel)
            + 12.0 * min(1.0, active_contribs / 5.0)
            + 8.0 * min(1.0, mean_imp * 4.0),
            3,
        )
        needs_harder = bool(reserve_deficit > 0 or (active_contribs > 0 and recent_recs >= 3 and mean_imp < 0.02))
        ranked_families.append(
            {
                "checker_family": cf,
                "total_races": fs["total_races"],
                "active_open_races": fs["active_open_races"],
                "optimal_races": fs["optimal_races"],
                "total_cases": fs["total_cases"],
                "remaining_productive_search_opportunities": remaining,
                "headroom_demonstrated_cases": fs["headroom_demonstrated_cases"],
                "headroom_unknown_cases": fs["headroom_unknown_cases"],
                "proven_optimal_cases": fs["proven_optimal_cases"],
                "verifier_limited_cases": fs["verifier_limited_cases"],
                "recent_improvement_magnitude": {
                    "mean_relative_reduction": mean_imp,
                    "cumulative_relative_reduction": total_imp,
                    "strict_step_count": len(steps),
                },
                "first_record_velocity": {
                    "first_records_in_window": fs["recent_first_records"],
                    "first_records_per_day": first_vel,
                },
                "contributor_activity": {
                    "distinct_active_contributors": active_contribs,
                    "verified_records_in_window": recent_recs,
                },
                "rolling_reserve_target": rolling_reserve_target,
                "reserve_deficit_cases": reserve_deficit,
                "recommended_stage_races": int(math.ceil(reserve_deficit / 3.0)) if reserve_deficit > 0 else 0,
                "needs_harder_successor": needs_harder,
                "replenishment_priority_score": priority_score,
            }
        )

    ranked_families.sort(
        key=lambda row: (-float(row["replenishment_priority_score"]), str(row["checker_family"]))
    )
    return {
        "schema_version": "rtz-velocity-replenishment-v1",
        "auto_activated": False,
        "reference_utc": ref_dt.isoformat().replace("+00:00", "Z"),
        "recent_window_days": window_days,
        "target_reserve_per_family": base_reserve,
        "total_remaining_productive_cases": sum(
            r["remaining_productive_search_opportunities"] for r in ranked_families
        ),
        "families_below_reserve": [
            r["checker_family"] for r in ranked_families if r["reserve_deficit_cases"] > 0
        ],
        "families": ranked_families,
    }


def _collect_open_race_versions(
    open_races: Mapping[str, Any] | None,
) -> dict[str, int]:
    """Return map race_id -> highest already-open spec_version in open_races.json."""
    out: dict[str, int] = {}
    if not isinstance(open_races, Mapping):
        return out
    for row in open_races.get("races") or []:
        if not isinstance(row, Mapping):
            continue
        rid = str(row.get("race_id") or "").strip().upper()
        if not rid:
            continue
        sv = int(row.get("spec_version") or 1)
        if sv > out.get(rid, 0):
            out[rid] = sv
    return out


def run_replenishment_staging(
    *,
    saturation_registry: Mapping[str, Any] | None,
    equivalence_registry: Mapping[str, Any] | None = None,
    open_races: Mapping[str, Any] | None = None,
    headroom_report: Mapping[str, Any] | None = None,
    ledger_events: Sequence[Mapping[str, Any]] = (),
    staging_dir: Path = DEFAULT_STAGING_DIR,
    base_seed: int = 20260700,
    max_staged: int = 6,
) -> dict[str, Any]:
    """Generate staged successor candidates ONLY into `staging_dir` (never activates)."""
    triggers = detect_replenishment_triggers(saturation_registry)
    known_fps = _collect_existing_fingerprints(equivalence_registry)
    open_versions = _collect_open_race_versions(open_races)
    velocity_summary = (
        compute_velocity_replenishment_scores(
            open_races=open_races,
            headroom_report=headroom_report,
            ledger_events=ledger_events,
        )
        if isinstance(open_races, Mapping) and open_races.get("races")
        else None
    )
    if velocity_summary is not None:
        fam_prio = {
            str(f["checker_family"]): float(f["replenishment_priority_score"])
            for f in velocity_summary["families"]
        }
        triggers = sorted(
            triggers,
            key=lambda t: (-fam_prio.get(str(t.get("checker_family") or ""), 0.0), str(t.get("race_id") or "")),
        )
    staged: list[dict[str, Any]] = []
    skipped_duplicates: list[dict[str, Any]] = []
    skipped_unsupported: list[dict[str, Any]] = []
    skipped_already_open: list[dict[str, Any]] = []

    tier_before: dict[str, int] = {}
    if isinstance(saturation_registry, Mapping):
        raw_td = (
            (saturation_registry.get("inventory_health") or {}).get("tier_distribution")
            or saturation_registry.get("tier_distribution")
            or {}
        )
        if isinstance(raw_td, Mapping):
            tier_before = {str(k): int(v) for k, v in raw_td.items() if isinstance(v, int)}
    uses_tier_prefix = any(k.startswith("tier_") for k in tier_before)
    tier_projected = dict(tier_before)

    for idx, trig in enumerate(triggers):
        if len(staged) + len(skipped_duplicates) >= max(0, int(max_staged)):
            break
        rid = str(trig["race_id"])
        next_ver = int(trig.get("spec_version") or 0) + 1
        target_tier = int(trig.get("target_tier") or 3)
        seed = base_seed + idx * 101
        checker_family = str(trig.get("checker_family") or "")
        alg_submode = str(trig.get("alg_submode") or "")

        if open_versions.get(rid.upper(), 0) >= next_ver:
            skipped_already_open.append(
                {
                    "race_id": rid,
                    "spec_version": next_ver,
                    "open_spec_version": open_versions[rid.upper()],
                    "trigger_reason": trig["reason"],
                    "reason": "already_open_in_open_races_json",
                }
            )
            continue

        if rid == "H07" and next_ver == 2:
            pkg = generate_h07_v2_successor(seed=seed)
        else:
            gen_name = _resolve_generator_name(checker_family, alg_submode)
            if gen_name is None:
                skipped_unsupported.append(
                    {
                        "race_id": rid,
                        "spec_version": next_ver,
                        "trigger_reason": trig["reason"],
                        "checker_family": checker_family,
                        "reason": f"no_generator_registered_for_{checker_family}",
                    }
                )
                continue
            gen_fn = GENERATOR_REGISTRY[gen_name]
            out_rid = rid if rid.startswith("GEN_") else f"{rid}"
            extra_kwargs: dict[str, Any] = {}
            if gen_name == "BilinearArithGenerator":
                extra_kwargs["mode"] = "matmul_tensor"
                extra_kwargs["randomize_blocks"] = True
            pkg = gen_fn(
                race_id=out_rid,
                spec_version=next_ver,
                seed=seed,
                difficulty_tier=target_tier,
                title=f"Staged successor for {rid} v{next_ver} ({trig['reason']})",
                **extra_kwargs,
            )

        fp = _package_fingerprint(pkg)
        if fp in known_fps:
            skipped_duplicates.append({"race_id": pkg.race_id, "spec_version": pkg.spec_version, "fingerprint": fp})
            continue
        known_fps.add(fp)

        pkg_dir = staging_dir / pkg.race_id / f"v{pkg.spec_version}"
        write_generated_package(pkg, pkg_dir)
        staged.append(
            {
                "race_id": pkg.race_id,
                "spec_version": pkg.spec_version,
                "trigger_reason": trig["reason"],
                "checker_family": checker_family,
                "generator_id": pkg.generator_id,
                "generator_digest": pkg.generator_digest,
                "fingerprint": fp,
                "difficulty_tier": pkg.difficulty_tier,
                "case_count": len(pkg.cases),
                "staged_path": str(pkg_dir),
                "auto_activated": False,
            }
        )
        tkey = f"tier_{pkg.difficulty_tier}" if uses_tier_prefix else str(pkg.difficulty_tier)
        tier_projected[tkey] = tier_projected.get(tkey, 0) + len(pkg.cases)

    report = {
        "schema_version": "rtz-replenishment-report-v1",
        "auto_activated": False,
        "staging_dir": str(staging_dir),
        "trigger_count": len(triggers),
        "staged_count": len(staged),
        "skipped_duplicate_count": len(skipped_duplicates),
        "skipped_unsupported_count": len(skipped_unsupported),
        "skipped_already_open_count": len(skipped_already_open),
        "tier_balance_before": tier_before,
        "tier_balance_projected": tier_projected,
        "staged": staged,
        "skipped_duplicates": skipped_duplicates,
        "skipped_unsupported": skipped_unsupported,
        "skipped_already_open": skipped_already_open,
        **({"velocity_replenishment": velocity_summary} if velocity_summary is not None else {}),
    }
    staging_dir.mkdir(parents=True, exist_ok=True)
    (staging_dir / "replenishment_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Staging-ONLY automatic challenge replenishment (never activates races)."
    )
    parser.add_argument(
        "--stage",
        action="store_true",
        help="Generate successor candidates strictly into --staging-dir.",
    )
    parser.add_argument("--saturation", type=Path, default=DEFAULT_SATURATION_PATH)
    parser.add_argument("--equivalence", type=Path, default=DEFAULT_EQUIVALENCE_PATH)
    parser.add_argument("--open-races", type=Path, default=None)
    parser.add_argument("--headroom", type=Path, default=DEFAULT_HEADROOM_PATH)
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    parser.add_argument("--staging-dir", type=Path, default=DEFAULT_STAGING_DIR)
    parser.add_argument("--base-seed", type=int, default=20260700)
    parser.add_argument("--max-staged", type=int, default=8)
    parser.add_argument(
        "--velocity-report",
        action="store_true",
        help="Emit velocity-aware family replenishment scores and rolling reserve recommendations.",
    )
    args = parser.parse_args(argv)

    sat = json.loads(args.saturation.read_text(encoding="utf-8")) if args.saturation.is_file() else {}
    eq = json.loads(args.equivalence.read_text(encoding="utf-8")) if args.equivalence.is_file() else {}
    open_path = args.open_races
    if open_path is None and (
        args.velocity_report
        or args.staging_dir.resolve() == DEFAULT_STAGING_DIR.resolve()
        or args.saturation.resolve() == DEFAULT_SATURATION_PATH.resolve()
    ):
        open_path = DEFAULT_OPEN_RACES_PATH
    open_doc = json.loads(open_path.read_text(encoding="utf-8")) if (open_path is not None and open_path.is_file()) else None
    hr_doc = json.loads(args.headroom.read_text(encoding="utf-8")) if args.headroom.is_file() else None
    ledger_evs = load_ledger_events(args.ledger)

    if args.velocity_report:
        if open_doc is None:
            raise SystemExit("ERROR: --velocity-report requires an open_races.json file.")
        print(
            json.dumps(
                compute_velocity_replenishment_scores(
                    open_races=open_doc,
                    headroom_report=hr_doc,
                    ledger_events=ledger_evs,
                ),
                indent=2,
            )
        )
        return 0

    if not args.stage:
        triggers = detect_replenishment_triggers(sat)
        print(
            json.dumps(
                {
                    "schema_version": "rtz-replenishment-dry-run-v1",
                    "auto_activated": False,
                    "trigger_count": len(triggers),
                    "triggers": triggers,
                },
                indent=2,
            )
        )
        return 0

    report = run_replenishment_staging(
        saturation_registry=sat,
        equivalence_registry=eq,
        open_races=open_doc,
        headroom_report=hr_doc,
        ledger_events=ledger_evs,
        staging_dir=args.staging_dir,
        base_seed=args.base_seed,
        max_staged=args.max_staged,
    )
    print(
        json.dumps(
            {
                "auto_activated": report["auto_activated"],
                "trigger_count": report["trigger_count"],
                "staged_count": report["staged_count"],
                "skipped_duplicate_count": report["skipped_duplicate_count"],
                "skipped_unsupported_count": report["skipped_unsupported_count"],
                "skipped_already_open_count": report["skipped_already_open_count"],
                "report_path": str(args.staging_dir / "replenishment_report.json"),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
