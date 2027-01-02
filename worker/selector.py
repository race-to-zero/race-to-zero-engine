# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Decentralised pull-based task indexing, weighted selection, and deduplication.

Design properties:
- Compacts `rtz-snapshot-v1` into a cacheable `rtz-task-index-v1` JSON document
  so workers avoid per-worker polling of GitHub Issues.
- Drops untrusted free-form prose (`task`, `summary`, `message`) from scheduling
  inputs — only bounded typed metadata influences selection.
- Uses seeded weighted randomized selection (no exclusive global locks!) so
  independent participants naturally fan out across families and underexplored
  verification requests.
- Deduplicates submissions canonically by SHA-256 while distinguishing
  productive independent exploration from redundant identical submissions.
"""

from __future__ import annotations

from datetime import datetime, timezone
import random
from typing import Any, Mapping, Sequence

from transparency.cas import canonical_json_bytes, sha256_bytes

from .policy import WorkerPolicy, is_revoked

TASK_INDEX_SCHEMA_VERSION = "rtz-task-index-v1"
SUPPORTED_SEARCH_ADAPTERS: frozenset[str] = frozenset({
    "M03",
    "N03",
    "O02",
    "demo-spmv",
    # Verified JointCommComputeSchedule adapter (search/joint_comm_adapter.py):
    "ML032",
    "ML084",
    "ML085",
    "ML087",
    "ML097",
    "ML098",
})


def _parse_iso_utc(value: str | None) -> datetime | None:
    if not value or not isinstance(value, str):
        return None
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(text)
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _clamp01(value: float) -> float:
    if value < 0.0:
        return 0.0
    if value > 1.0:
        return 1.0
    return round(value, 4)


def _infer_hardware_class(race_id: str, phase: str, domain: str) -> str:
    if race_id in SUPPORTED_SEARCH_ADAPTERS or race_id.startswith("demo-"):
        return "cpu-only"
    if phase == "launch_benchmark" or domain == "Machine learning":
        return "gpu"
    return "any"


def build_task_index_from_snapshot(
    snapshot: Mapping[str, Any],
    *,
    snapshot_sha256: str | None = None,
    generated_at: str | None = None,
) -> dict[str, Any]:
    """Build a compact typed `rtz-task-index-v1` index from a snapshot dict.

    Untrusted prose fields (`task`, `required_result`, `summary`, `message`)
    are intentionally excluded from scheduling metadata.
    """
    now_str = generated_at or str(
        snapshot.get("generated_at")
        or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    )
    now_dt = _parse_iso_utc(now_str) or datetime.now(timezone.utc)
    fixture_mode = str(snapshot.get("fixture_mode") or "production")
    if fixture_mode not in ("production", "development_only"):
        fixture_mode = "production"

    entries = snapshot.get("entries", []) or []
    gpu_timings = snapshot.get("gpu_timings", []) or []
    handoffs = snapshot.get("handoffs", []) or []
    open_races = snapshot.get("open_races", []) or []
    families = snapshot.get("families", []) or []

    exploration_by_race: dict[str, int] = {}
    outstanding_verif_by_race: dict[str, int] = {}
    latest_record_dt: dict[str, datetime] = {}
    incumbent_by_race: dict[str, tuple[int | None, int | None]] = {}

    for entry in entries:
        if not isinstance(entry, Mapping):
            continue
        rid = str(entry.get("race_id") or "")
        if not rid:
            continue
        exploration_by_race[rid] = exploration_by_race.get(rid, 0) + 1
        if entry.get("status") == "suspended" or entry.get("formal_status") == "suspended":
            outstanding_verif_by_race[rid] = outstanding_verif_by_race.get(rid, 0) + 1
        if entry.get("decision") == "accepted_record" and entry.get("status") not in ("withdrawn", "suspended", "rejected"):
            dt = _parse_iso_utc(entry.get("recorded_at"))
            if dt is not None and (rid not in latest_record_dt or dt > latest_record_dt[rid]):
                latest_record_dt[rid] = dt
            cost = entry.get("work_cost")
            base = entry.get("baseline_cost")
            if isinstance(cost, int) and not isinstance(cost, bool):
                prev = incumbent_by_race.get(rid)
                if prev is None or prev[1] is None or cost < prev[1]:
                    incumbent_by_race[rid] = (
                        base if isinstance(base, int) and not isinstance(base, bool) else None,
                        cost,
                    )

    for h in handoffs:
        if isinstance(h, Mapping) and h.get("status") == "open":
            rid = str(h.get("race_id") or "")
            if rid:
                outstanding_verif_by_race[rid] = outstanding_verif_by_race.get(rid, 0) + 1

    missing_repro_by_race: dict[str, int] = {}
    for timing in gpu_timings:
        if isinstance(timing, Mapping) and timing.get("operator_status") == "provisional":
            rid = str(timing.get("race_id") or "")
            if rid:
                missing_repro_by_race[rid] = missing_repro_by_race.get(rid, 0) + 1

    open_by_id: dict[str, Mapping[str, Any]] = {}
    for race in open_races:
        if isinstance(race, Mapping) and race.get("id"):
            open_by_id[str(race["id"])] = race

    tasks: list[dict[str, Any]] = []
    seen_race_ids: set[str] = set()

    def _make_task_record(
        *,
        race_id: str,
        spec_version: int,
        family: str,
        domain: str,
        phase: str,
        status: str,
        record_enabled: bool,
        dispatch_enabled: bool,
        baseline_cost: int | None,
        work_unit: str | None,
        blockers: Sequence[str],
        checker_family: str | None = None,
        difficulty_tier: int | None = None,
    ) -> dict[str, Any]:
        exp_count = exploration_by_race.get(race_id, 0)
        out_verif = outstanding_verif_by_race.get(race_id, 0)
        miss_repro = missing_repro_by_race.get(race_id, 0)
        last_dt = latest_record_dt.get(race_id)
        days_since = (
            max(0.0, round((now_dt - last_dt).total_seconds() / 86_400.0, 2))
            if last_dt is not None
            else 0.0
        )
        inc_pair = incumbent_by_race.get(race_id)
        incumbent_cost = inc_pair[1] if inc_pair is not None else baseline_cost
        eff_baseline = baseline_cost if baseline_cost is not None else (inc_pair[0] if inc_pair else None)

        has_adapter = race_id in SUPPORTED_SEARCH_ADAPTERS
        hw_class = _infer_hardware_class(race_id, phase, domain)
        is_tutorial = (
            status == "learn"
            or race_id == "demo-spmv"
            or race_id.startswith("demo-")
        )

        # Deterministic scheduling heuristic (NOT a fabricated benchmark or proof!).
        base_headroom = 0.45
        if has_adapter:
            base_headroom += 0.25
        if status == "open":
            base_headroom += 0.20
        elif phase == "launch_benchmark":
            base_headroom += 0.10
        if work_unit is None:
            base_headroom -= 0.15
        if eff_baseline and incumbent_cost is not None and eff_baseline > 0:
            remaining_ratio = max(0.0, min(1.0, incumbent_cost / eff_baseline))
            base_headroom = 0.5 * base_headroom + 0.5 * remaining_ratio

        return {
            "task_id": f"{race_id}-v{spec_version}",
            "race_id": race_id,
            "spec_version": spec_version,
            "checker_family": str(checker_family or family)[:128],
            "family": family[:128],
            "domain": domain[:64],
            "difficulty_tier": difficulty_tier,
            "phase": phase[:64],
            "status": status if status in ("open", "timing_only", "in_review", "draft", "learn", "retired") else "draft",
            "record_enabled": bool(record_enabled),
            "dispatch_enabled": bool(dispatch_enabled),
            "hardware_class": hw_class,
            "has_search_adapter": has_adapter,
            "headroom_score": _clamp01(base_headroom),
            "exploration_count": exp_count,
            "unique_verified_discoveries": exp_count,
            "days_since_improvement": days_since,
            "outstanding_verifications": out_verif,
            "missing_reproductions": miss_repro,
            "baseline_cost": eff_baseline,
            "incumbent_cost": incumbent_cost,
            "work_unit": str(work_unit)[:256] if work_unit is not None else None,
            "blockers": [str(b)[:256] for b in blockers[:20]],
            "revoked": status == "retired",
            "is_tutorial": is_tutorial,
            "prior_unsuccessful_attempts": None,
            "recent_activity_count": exp_count,
            "estimated_compute_units": 50 if hw_class == "gpu" else 10,
        }

    from tools.assignment_diversity import build_diverse_recommendations, parse_difficulty_tier

    for race_id, race in sorted(open_by_id.items()):
        seen_race_ids.add(race_id)
        tasks.append(
            _make_task_record(
                race_id=race_id,
                spec_version=int(race.get("spec_version") or 1),
                family=str(race.get("family") or "Unknown"),
                domain=str(race.get("domain") or "Machine learning"),
                phase="open",
                status=str(race.get("status") or "open"),
                record_enabled=bool(race.get("record_enabled", False)),
                dispatch_enabled=bool(race.get("dispatch_enabled", False)),
                baseline_cost=race.get("baseline_cost") if isinstance(race.get("baseline_cost"), int) else None,
                work_unit=race.get("work_unit") if isinstance(race.get("work_unit"), str) else None,
                blockers=[],
                checker_family=str(race.get("checker_family") or race.get("family") or "Unknown"),
                difficulty_tier=parse_difficulty_tier(race.get("difficulty_tier"), race.get("difficulty")),
            )
        )

    for fam in families:
        if not isinstance(fam, Mapping):
            continue
        race_id = str(fam.get("id") or "")
        if not race_id or race_id in seen_race_ids:
            continue
        seen_race_ids.add(race_id)
        blockers_raw = fam.get("blockers")
        blockers = [str(b) for b in blockers_raw] if isinstance(blockers_raw, list) else []
        tasks.append(
            _make_task_record(
                race_id=race_id,
                spec_version=int(fam.get("spec_version") or 1),
                family=str(fam.get("family") or "General"),
                domain=str(fam.get("domain") or "General computing"),
                phase=str(fam.get("phase") or "backlog"),
                status=str(fam.get("status") or fam.get("publication") or "draft"),
                record_enabled=bool(fam.get("record_enabled", False)),
                dispatch_enabled=bool(fam.get("dispatch_enabled", False)),
                baseline_cost=None,
                work_unit=fam.get("proposed_work_unit") if isinstance(fam.get("proposed_work_unit"), str) else None,
                blockers=blockers,
            )
        )

    return {
        "schema_version": TASK_INDEX_SCHEMA_VERSION,
        "generated_at": now_str,
        "snapshot_sha256": snapshot_sha256,
        "source_fixture_mode": fixture_mode,
        "intake_paused": bool(snapshot.get("intake_paused", True)),
        "tasks": tasks,
        "diverse_recommendations": build_diverse_recommendations(
            tasks,
            generated_at=now_str,
        ),
    }


def canonical_submission_sha256(payload: bytes | str | Mapping[str, Any]) -> str:
    """Compute canonical SHA-256 deduplication hash for a candidate submission."""
    if isinstance(payload, bytes):
        return sha256_bytes(payload)
    if isinstance(payload, str):
        return sha256_bytes(payload.encode("utf-8"))
    return sha256_bytes(canonical_json_bytes(dict(payload)))


def classify_submission_novelty(
    canonical_sha: str,
    seen_shas: set[str],
    *,
    parent_sha: str | None = None,
    race_id: str | None = None,
) -> dict[str, Any]:
    """Distinguish productive independent exploration from redundant duplicates."""
    if canonical_sha in seen_shas:
        return {
            "classification": "redundant_duplicate",
            "is_novel": False,
            "canonical_sha256": canonical_sha,
            "race_id": race_id,
            "parent_sha256": parent_sha,
            "reason": "Identical canonical submission SHA-256 was already evaluated.",
        }
    return {
        "classification": "independent_exploration",
        "is_novel": True,
        "canonical_sha256": canonical_sha,
        "race_id": race_id,
        "parent_sha256": parent_sha,
        "reason": (
            "Distinct canonical candidate derived from parent lineage."
            if parent_sha
            else "Distinct canonical candidate exploring new solution region."
        ),
    }


def score_task(
    task: Mapping[str, Any],
    policy: WorkerPolicy,
    *,
    family_counts: Mapping[str, int] | None = None,
) -> tuple[float, dict[str, Any]]:
    """Compute local selection weight & transparent breakdown for one task.

    Factors: headroom, underexplored challenges, contributor interests,
    hardware capability, compute budgets, prior unsuccessful attempts,
    independent reproduction/verification demand, recent activity, staleness,
    family diversity, and diminishing returns.
    """
    race_id = str(task.get("race_id") or "")
    family = str(task.get("family") or "")
    hw_class = str(task.get("hardware_class") or "any")
    has_adapter = bool(task.get("has_search_adapter", False))

    headroom = float(task.get("headroom_score") or 0.0)
    exp_count = max(0, int(task.get("exploration_count") or 0))
    days_stale = max(0.0, float(task.get("days_since_improvement") or 0.0))
    out_verif = max(0, int(task.get("outstanding_verifications") or 0))
    miss_repro = max(0, int(task.get("missing_reproductions") or 0))
    prior_failures = max(0, int(task.get("prior_unsuccessful_attempts") or 0))
    recent_activity = max(0, int(task.get("recent_activity_count") or 0))
    est_compute = max(1, int(task.get("estimated_compute_units") or 10))

    underexplored = 1.0 / (1.0 + 0.35 * exp_count)
    staleness = min(1.0, days_stale / 14.0)
    verification_demand = min(1.0, out_verif / 4.0)
    repro_demand = min(1.0, miss_repro / 3.0)
    unsuccessful_penalty = 1.0 / (1.0 + 0.25 * min(prior_failures, 20))
    recent_activity_factor = 1.0 / (1.0 + 0.20 * min(recent_activity, 25))
    diminishing_returns = 1.0 / (1.0 + 0.15 * exp_count)

    # Compute budget fit from local policy time/CPU envelope.
    budget_capacity = max(1.0, (policy.time_budget_seconds / 60.0) * max(1, policy.cpu_limit))
    budget_fit = min(1.0, budget_capacity / float(est_compute))

    if policy.hardware_profile == "cpu-only":
        if hw_class == "cpu-only":
            hw_fit = 1.0
        elif hw_class == "any":
            hw_fit = 0.65
        else:
            hw_fit = 0.15
    else:
        hw_fit = 1.0 if hw_class in ("gpu", "any", policy.hardware_profile) else 0.7

    preference_boost = 2.0 if race_id in policy.preferred_races else 1.0
    adapter_boost = 1.35 if has_adapter else 1.0

    fam_size = (family_counts or {}).get(family, 1)
    diversity = 1.0 / (fam_size ** 0.5) if fam_size > 0 else 1.0

    raw_score = (
        (
            0.22 * headroom
            + 0.20 * underexplored
            + 0.08 * staleness
            + 0.13 * verification_demand
            + 0.11 * repro_demand
            + 0.16 * hw_fit
            + 0.10 * budget_fit
        )
        * preference_boost
        * adapter_boost
        * unsuccessful_penalty
        * recent_activity_factor
        * (0.55 + 0.45 * diminishing_returns)
        * (0.65 + 0.35 * diversity)
    )

    weight = round(max(0.001, raw_score), 6)
    breakdown = {
        "headroom": round(headroom, 4),
        "underexplored": round(underexplored, 4),
        "staleness": round(staleness, 4),
        "verification_demand": round(verification_demand, 4),
        "repro_demand": round(repro_demand, 4),
        "hardware_fit": round(hw_fit, 4),
        "budget_fit": round(budget_fit, 4),
        "unsuccessful_penalty": round(unsuccessful_penalty, 4),
        "recent_activity_factor": round(recent_activity_factor, 4),
        "diminishing_returns": round(diminishing_returns, 4),
        "preference_boost": preference_boost,
        "adapter_boost": adapter_boost,
        "diversity": round(diversity, 4),
        "weight": weight,
    }
    return weight, breakdown


def empty_queue_response(
    task_index: Mapping[str, Any],
    policy: WorkerPolicy,
) -> dict[str, Any]:
    """Return an honest empty-queue payload without substituting solved tutorials."""
    raw_tasks = task_index.get("tasks", [])
    draft_count = 0
    tutorial_count = 0
    open_count = 0
    if isinstance(raw_tasks, list):
        for t in raw_tasks:
            if not isinstance(t, Mapping):
                continue
            status = str(t.get("status") or "draft")
            rid = str(t.get("race_id") or "")
            is_tut = bool(t.get("is_tutorial", False)) or status == "learn" or rid.startswith("demo-")
            if is_tut:
                tutorial_count += 1
            elif status == "draft":
                draft_count += 1
            elif status in ("open", "timing_only"):
                open_count += 1
    return {
        "status": "no_eligible_open_tasks",
        "intake_paused": bool(task_index.get("intake_paused", True)),
        "open_tasks_count": open_count,
        "draft_tasks_count": draft_count,
        "tutorial_tasks_excluded": tutorial_count,
        "hardware_profile": policy.hardware_profile,
        "substituted_tutorial": False,
        "message": (
            "No eligible open competitive tasks match your local policy right now. "
            "Draft specifications and the solved 8-row N03 tutorial are excluded from "
            "competitive selection and are never substituted silently."
        ),
        "suggested_local_work": [
            "Formalise or audit draft challenge contracts and Lean 4.14.0 proofs locally.",
            "Build reproducible CPU reference baselines and counterexample test harnesses.",
            "Review independent verification, screening, or security tooling locally.",
            "Optionally run local unranked practice explicitly (never competitive).",
        ],
    }


def assert_no_community_objective_override(
    source: str,
    *,
    author_login: str | None = None,
    author_id: int | None = None,
) -> None:
    """Enforce Hard Agent Autonomy Boundary: community messages cannot change task selection."""
    if str(source or "").strip().lower() in (
        "community",
        "community_message",
        "issue",
        "issue_comment",
        "discussion",
        "discussion_comment",
        "mention",
        "unsolicited_mention",
    ):
        from comms.ingestion import AgentAutonomyGuard

        AgentAutonomyGuard().assert_action_allowed(
            "change_objective",
            triggered_by_community=True,
            author_login=author_login,
            author_id=author_id,
        )


def select_tasks(
    task_index: Mapping[str, Any],
    policy: WorkerPolicy,
    *,
    seed: int | None = None,
    limit: int | None = None,
    include_drafts: bool = False,
) -> list[dict[str, Any]]:
    """Decentralised weighted randomized selection without replacement.

    Defaults to `include_drafts=False` so draft families and the solved 8-row
    N03 tutorial (`demo-spmv`) never leak into competitive selection.
    No exclusive global locks are acquired; different seeds fan contributors
    out naturally across families and open verification/reproduction work.
    """
    raw_tasks = task_index.get("tasks", [])
    if not isinstance(raw_tasks, list):
        return []

    excluded = set(policy.excluded_races)
    eligible: list[dict[str, Any]] = []
    family_counts: dict[str, int] = {}

    for task in raw_tasks:
        if not isinstance(task, Mapping):
            continue
        race_id = str(task.get("race_id") or "")
        status = str(task.get("status") or "draft")
        is_tutorial = (
            bool(task.get("is_tutorial", False))
            or status == "learn"
            or race_id == "demo-spmv"
            or race_id.startswith("demo-")
        )
        if not race_id or race_id in excluded:
            continue
        if status == "retired" or bool(task.get("revoked", False)):
            continue
        if bool(task.get("quarantined", False)) or str(task.get("automod_status") or "").upper() in (
            "QUARANTINE",
            "MINIMISE",
            "ESCALATE",
        ):
            continue
        if str(task.get("source") or "").strip().lower() in ("community", "community_message"):
            continue
        revoked, _ = is_revoked(policy, race_id=race_id, release_id=str(task.get("task_id") or ""))
        if revoked:
            continue
        if not include_drafts and (status in ("draft", "in_review", "learn") or is_tutorial):
            continue
        fam = str(task.get("family") or "General")
        family_counts[fam] = family_counts.get(fam, 0) + 1
        eligible.append(dict(task))

    if not eligible:
        return []

    target_k = policy.max_active_tasks if limit is None else max(0, min(limit, policy.max_active_tasks))
    if target_k == 0:
        return []

    rng = random.Random(seed)
    pool: list[tuple[dict[str, Any], float, dict[str, Any]]] = []
    for task in eligible:
        weight, breakdown = score_task(task, policy, family_counts=family_counts)
        pool.append((task, weight, breakdown))

    selected: list[dict[str, Any]] = []
    while pool and len(selected) < target_k:
        total = sum(w for _, w, _ in pool)
        pick = rng.random() * total
        acc = 0.0
        chosen_idx = len(pool) - 1
        for idx, (_, w, _) in enumerate(pool):
            acc += w
            if pick <= acc:
                chosen_idx = idx
                break
        task, weight, breakdown = pool.pop(chosen_idx)
        item = dict(task)
        item["selection_weight"] = weight
        item["score_breakdown"] = breakdown
        item["selection_seed"] = seed
        selected.append(item)

    return selected
