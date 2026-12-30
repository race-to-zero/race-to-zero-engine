#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Independent freshness monitor and bounded recovery dispatcher across RtZ pipelines.

Monitors four independent subsystems strictly via read-only state inspection and
dispatches bounded, cooldown-guarded `workflow_dispatch` recoveries when GitHub
Actions throttles scheduled cron triggers:
1. AutoMod (`open-algorithm-agents/automod.yml`) via `automod-state/automod/clearance_index.json`.
2. PR sweeper (`open-algorithm-agents/sweep-open-prs.yml`) when open PRs exist and last run is stale.
3. Durable publish queue (`open-algorithm-agents/publish-queue-drain.yml`) when pending tickets sit idle.
4. Community snapshot (`race-to-zero-engine/sync-discussions.yml`) via `live_activity_snapshot.json`.

Security boundaries:
- ZERO community triggers (`issues`, `issue_comment`, `discussion`, `pull_request_target`).
- NEVER weakens, bypasses, or clears moderation state (always fail-closed).
- NEVER checks out untrusted PR code or promotes community prose into instructions.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
import sys
from typing import Any, Callable, Mapping
import urllib.error
import urllib.request

FLAGSHIP_REPO = "race-to-zero/open-algorithm-agents"
ENGINE_REPO = "race-to-zero/race-to-zero-engine"

AUTOMOD_CLEARANCE_URL = (
    f"https://raw.githubusercontent.com/{FLAGSHIP_REPO}/automod-state/automod/clearance_index.json"
)
AUTOMOD_QUARANTINE_URL = (
    f"https://raw.githubusercontent.com/{FLAGSHIP_REPO}/automod-state/automod/quarantine_index.json"
)
LIVE_ACTIVITY_URL = (
    f"https://raw.githubusercontent.com/{ENGINE_REPO}/discussions-snapshot/community/live_activity_snapshot.json"
)
LEDGER_URL = (
    f"https://raw.githubusercontent.com/{ENGINE_REPO}/competition-data/events/ledger.jsonl"
)

ACTIVE_STATUSES = frozenset({"queued", "in_progress", "waiting", "pending", "requested"})

HttpFn = Callable[
    [str, str, dict[str, Any] | None, dict[str, str]],
    tuple[int, Any],
]


def _parse_iso_utc(raw: Any) -> datetime | None:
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


def _default_http(
    method: str,
    url: str,
    payload: dict[str, Any] | None,
    headers: dict[str, str],
) -> tuple[int, Any]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    hdrs = dict(headers)
    if data is not None:
        hdrs["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            if not raw.strip():
                return int(resp.status), None
            try:
                return int(resp.status), json.loads(raw)
            except json.JSONDecodeError:
                return int(resp.status), raw
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")[:300]
        return int(exc.code), {"error": body}


def _api_headers(token: str) -> dict[str, str]:
    h = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "rtz-freshness-watchdog/1.0",
    }
    if token:
        h["Authorization"] = f"Bearer {token}"
    return h


def _check_latest_run(
    http: HttpFn,
    repo: str,
    workflow_file: str,
    token: str,
    now: datetime,
) -> dict[str, Any]:
    status, body = http(
        "GET",
        f"https://api.github.com/repos/{repo}/actions/workflows/{workflow_file}/runs?per_page=10",
        None,
        _api_headers(token),
    )
    if status != 200 or not isinstance(body, Mapping):
        return {"ok": False, "http_status": status, "active": False, "age_seconds": None, "last_created_utc": None, "last_conclusion": None}
    runs = body.get("workflow_runs")
    if not isinstance(runs, list) or not runs:
        return {"ok": True, "http_status": status, "active": False, "age_seconds": None, "last_created_utc": None, "last_conclusion": None}
    active = any(str(r.get("status") or "").lower() in ACTIVE_STATUSES for r in runs if isinstance(r, Mapping))
    latest = runs[0] if isinstance(runs[0], Mapping) else {}
    created = _parse_iso_utc(latest.get("created_at"))
    age = int(max(0, (now - created).total_seconds())) if created is not None else None
    return {
        "ok": True,
        "http_status": status,
        "active": active,
        "age_seconds": age,
        "last_created_utc": latest.get("created_at"),
        "last_conclusion": latest.get("conclusion"),
        "last_run_id": latest.get("id"),
    }


def _maybe_dispatch(
    http: HttpFn,
    *,
    repo: str,
    workflow_file: str,
    token: str,
    run_info: Mapping[str, Any],
    cooldown_seconds: int,
    dry_run: bool,
    reason: str,
    inputs: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if run_info.get("active"):
        return {"action": "skipped_active_run", "reason": reason}
    last_age = run_info.get("age_seconds")
    if isinstance(last_age, int) and last_age < cooldown_seconds:
        return {"action": "skipped_cooldown", "reason": reason, "cooldown_remaining_seconds": cooldown_seconds - last_age}
    if dry_run:
        return {"action": "would_dispatch", "reason": reason}
    if not token:
        return {"action": "skipped_no_token", "reason": reason}
    payload: dict[str, Any] = {"ref": "main"}
    if inputs:
        payload["inputs"] = inputs
    st, _ = http(
        "POST",
        f"https://api.github.com/repos/{repo}/actions/workflows/{workflow_file}/dispatches",
        payload,
        _api_headers(token),
    )
    if 200 <= st < 300:
        return {"action": "dispatched", "reason": reason, "http_status": st}
    return {"action": "dispatch_failed", "reason": reason, "http_status": st}


def check_pipeline_freshness(
    *,
    flagship_token: str = "",
    engine_token: str = "",
    stale_after_seconds: int = 1800,
    cooldown_seconds: int = 600,
    queue_cooldown_seconds: int = 300,
    pending_cooldown_seconds: int = 180,
    post_publication: bool = False,
    dry_run: bool = False,
    now: datetime | None = None,
    http_fn: HttpFn | None = None,
) -> dict[str, Any]:
    http = http_fn if http_fn is not None else _default_http
    eff_now = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
    dispatches_triggered: list[dict[str, Any]] = []

    # 1. AutoMod moderation clearance freshness + pending publication reconciliation.
    raw_hdrs = {"User-Agent": "rtz-freshness-watchdog/1.0"}
    am_st, am_body = http("GET", AUTOMOD_CLEARANCE_URL, None, raw_hdrs)
    am_q_st, am_q_body = http("GET", AUTOMOD_QUARANTINE_URL, None, raw_hdrs)
    pending_pub_count = 0
    if am_q_st == 200 and isinstance(am_q_body, Mapping):
        q_entries = am_q_body.get("entries")
        if isinstance(q_entries, Mapping):
            pending_pub_count = sum(
                1
                for row in q_entries.values()
                if isinstance(row, Mapping)
                and row.get("active") is not False
                and row.get("pending_publication_reconcile") is True
            )
    am_run = _check_latest_run(http, FLAGSHIP_REPO, "automod.yml", flagship_token, eff_now)
    am_last_scan: str | None = None
    am_age: int | None = None
    am_cov: bool | None = None
    am_reason = "fresh"
    am_stale = False
    am_eff_cooldown = cooldown_seconds
    if am_st != 200 or not isinstance(am_body, Mapping):
        am_stale = True
        am_reason = f"clearance_fetch_http_{am_st}"
    else:
        am_last_scan = am_body.get("last_scan_utc") if isinstance(am_body.get("last_scan_utc"), str) else None
        am_cov = am_body.get("coverage_complete") is True
        dt = _parse_iso_utc(am_last_scan)
        if dt is None:
            am_stale = True
            am_reason = "clearance_missing_timestamp"
        else:
            am_age = int(max(0, (eff_now - dt).total_seconds()))
            if am_age > stale_after_seconds:
                am_stale = True
                am_reason = f"clearance_stale:{am_age}s>{stale_after_seconds}s"
            elif not am_cov:
                am_stale = True
                am_reason = "clearance_coverage_incomplete"
    if not am_stale and pending_pub_count > 0:
        am_stale = True
        am_reason = f"pending_publication_reconcile:{pending_pub_count}"
        am_eff_cooldown = pending_cooldown_seconds
    elif not am_stale and post_publication and (am_age is None or am_age > 600):
        am_stale = True
        am_reason = f"post_publication_refresh:{am_age}s"
        am_eff_cooldown = pending_cooldown_seconds

    am_recovery: dict[str, Any] = {"action": "none", "reason": "fresh"}
    if am_stale:
        am_recovery = _maybe_dispatch(
            http,
            repo=FLAGSHIP_REPO,
            workflow_file="automod.yml",
            token=flagship_token,
            run_info=am_run,
            cooldown_seconds=am_eff_cooldown,
            dry_run=dry_run,
            reason=am_reason,
            inputs={"reconcile_quarantine": "true"} if pending_pub_count > 0 else None,
        )
        if am_recovery["action"] in {"dispatched", "would_dispatch"}:
            dispatches_triggered.append({"workflow": f"{FLAGSHIP_REPO}/automod.yml", **am_recovery})

    # 2. PR sweeper freshness (only recover if open PRs exist).
    pr_st, pr_body = http(
        "GET",
        f"https://api.github.com/repos/{FLAGSHIP_REPO}/pulls?state=open&per_page=1",
        None,
        _api_headers(flagship_token),
    )
    has_open_prs = pr_st == 200 and isinstance(pr_body, list) and len(pr_body) > 0
    sw_run = _check_latest_run(http, FLAGSHIP_REPO, "sweep-open-prs.yml", flagship_token, eff_now)
    sw_age = sw_run.get("age_seconds")
    sw_stale = has_open_prs and (sw_age is None or sw_age > stale_after_seconds)
    sw_reason = (
        "no_open_prs"
        if not has_open_prs
        else (f"sweeper_stale:{sw_age}s>{stale_after_seconds}s" if sw_stale else "fresh")
    )
    sw_recovery: dict[str, Any] = {"action": "none", "reason": sw_reason}
    if sw_stale:
        sw_recovery = _maybe_dispatch(
            http,
            repo=FLAGSHIP_REPO,
            workflow_file="sweep-open-prs.yml",
            token=flagship_token,
            run_info=sw_run,
            cooldown_seconds=cooldown_seconds,
            dry_run=dry_run,
            reason=sw_reason,
        )
        if sw_recovery["action"] in {"dispatched", "would_dispatch"}:
            dispatches_triggered.append({"workflow": f"{FLAGSHIP_REPO}/sweep-open-prs.yml", **sw_recovery})

    # 3. Durable publish queue freshness.
    q_st, q_body = http(
        "GET",
        f"https://api.github.com/repos/{FLAGSHIP_REPO}/contents/queue/pending?ref=publish-queue-state",
        None,
        _api_headers(flagship_token),
    )
    pending_ticket_count = (
        len([x for x in q_body if isinstance(x, Mapping) and str(x.get("name") or "").endswith(".json")])
        if q_st == 200 and isinstance(q_body, list)
        else 0
    )
    dr_run = _check_latest_run(http, FLAGSHIP_REPO, "publish-queue-drain.yml", flagship_token, eff_now)
    dr_recovery: dict[str, Any] = {"action": "none", "reason": "queue_empty" if pending_ticket_count == 0 else "active_or_cooldown"}
    if pending_ticket_count > 0:
        dr_recovery = _maybe_dispatch(
            http,
            repo=FLAGSHIP_REPO,
            workflow_file="publish-queue-drain.yml",
            token=flagship_token,
            run_info=dr_run,
            cooldown_seconds=queue_cooldown_seconds,
            dry_run=dry_run,
            reason=f"pending_tickets:{pending_ticket_count}",
        )
        if dr_recovery["action"] in {"dispatched", "would_dispatch"}:
            dispatches_triggered.append({"workflow": f"{FLAGSHIP_REPO}/publish-queue-drain.yml", **dr_recovery})

    # 4. Community live activity snapshot freshness.
    cs_st, cs_body = http("GET", LIVE_ACTIVITY_URL, None, raw_hdrs)
    cs_run = _check_latest_run(http, ENGINE_REPO, "sync-discussions.yml", engine_token, eff_now)
    cs_synced: str | None = None
    cs_age: int | None = None
    cs_stale = False
    cs_reason = "fresh"
    if cs_st != 200 or not isinstance(cs_body, Mapping):
        cs_stale = True
        cs_reason = f"snapshot_fetch_http_{cs_st}"
    else:
        cs_synced = cs_body.get("synced_utc") if isinstance(cs_body.get("synced_utc"), str) else None
        dt = _parse_iso_utc(cs_synced)
        if dt is None:
            cs_stale = True
            cs_reason = "snapshot_missing_timestamp"
        else:
            cs_age = int(max(0, (eff_now - dt).total_seconds()))
            if cs_age > stale_after_seconds:
                cs_stale = True
                cs_reason = f"snapshot_stale:{cs_age}s>{stale_after_seconds}s"
    cs_eff_cooldown = cooldown_seconds
    if not cs_stale and post_publication and (cs_age is None or cs_age > 600):
        cs_stale = True
        cs_reason = f"post_publication_refresh:{cs_age}s"
        cs_eff_cooldown = pending_cooldown_seconds
    cs_recovery: dict[str, Any] = {"action": "none", "reason": "fresh"}
    if cs_stale:
        cs_recovery = _maybe_dispatch(
            http,
            repo=ENGINE_REPO,
            workflow_file="sync-discussions.yml",
            token=engine_token,
            run_info=cs_run,
            cooldown_seconds=cs_eff_cooldown,
            dry_run=dry_run,
            reason=cs_reason,
        )
        if cs_recovery["action"] in {"dispatched", "would_dispatch"}:
            dispatches_triggered.append({"workflow": f"{ENGINE_REPO}/sync-discussions.yml", **cs_recovery})

    # 5. Merged-PR ledger confirmation & alerting (reuses one closed-PRs + ledger fetch).
    #    - RSI@home [OPT-*]: read-only alert after 5m grace (never auto-rerolls).
    #    - Algorithm submissions: alert AND auto-dispatch reconcile-submissions.yml after 15m (900s).
    rsi_missing_prs: list[dict[str, Any]] = []
    rsi_ok = True
    rsi_reason = "ok"
    alg_missing_prs: list[dict[str, Any]] = []
    alg_ok = True
    alg_reason = "ok"
    alg_recovery: dict[str, Any] = {"action": "none", "reason": "ok"}
    cl_st, cl_body = http(
        "GET",
        f"https://api.github.com/repos/{FLAGSHIP_REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=30",
        None,
        _api_headers(flagship_token),
    )
    merged_recent_prs = [
        p
        for p in (cl_body if cl_st == 200 and isinstance(cl_body, list) else [])
        if isinstance(p, Mapping) and p.get("merged_at") and p.get("merge_commit_sha")
    ]
    opt_merged_prs = [
        p for p in merged_recent_prs if str(p.get("title") or "").strip().startswith("[OPT-")
    ]
    alg_merged_prs = [
        p
        for p in merged_recent_prs
        if str(p.get("title") or "").strip().startswith("[")
        and not str(p.get("title") or "").strip().startswith("[OPT-")
        and " v" in str(p.get("title") or "")
    ]
    if opt_merged_prs or alg_merged_prs:
        ld_st, ld_body = http("GET", LEDGER_URL, None, raw_hdrs)
        if ld_st != 200 or not isinstance(ld_body, str):
            rsi_ok = False
            rsi_reason = f"ledger_fetch_http_{ld_st}"
            alg_ok = False
            alg_reason = f"ledger_fetch_http_{ld_st}"
        else:
            seen_opt_merge_shas: set[str] = set()
            seen_opt_prs: set[int] = set()
            seen_alg_merge_shas: set[str] = set()
            seen_alg_prs: set[int] = set()
            for line in ld_body.splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    ev = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if not isinstance(ev, Mapping):
                    continue
                mc = str(ev.get("merge_commit_sha") or "").strip().lower()
                pr_no = ev.get("pr_number")
                ev_type = ev.get("type")
                if ev_type == "optimiser_evaluated":
                    if mc:
                        seen_opt_merge_shas.add(mc)
                    if isinstance(pr_no, int):
                        seen_opt_prs.add(pr_no)
                else:
                    if mc:
                        seen_alg_merge_shas.add(mc)
                    if isinstance(pr_no, int):
                        seen_alg_prs.add(pr_no)
                    eid = str(ev.get("event_id") or "")
                    if "-PR" in eid:
                        tail = eid.rsplit("-PR", 1)[-1]
                        if tail.isdigit():
                            seen_alg_prs.add(int(tail))
            for p in opt_merged_prs:
                merged_dt = _parse_iso_utc(p.get("merged_at"))
                if merged_dt is not None and (eff_now - merged_dt).total_seconds() < 300:
                    continue
                mc = str(p.get("merge_commit_sha") or "").strip().lower()
                pr_no = p.get("number")
                if mc not in seen_opt_merge_shas and (not isinstance(pr_no, int) or pr_no not in seen_opt_prs):
                    rsi_missing_prs.append(
                        {"pr_number": pr_no, "merge_commit_sha": mc, "merged_at": p.get("merged_at"), "title": p.get("title")}
                    )
            if rsi_missing_prs:
                rsi_ok = False
                rsi_reason = f"missing_optimiser_ledger_events:{len(rsi_missing_prs)}"
            for p in alg_merged_prs:
                merged_dt = _parse_iso_utc(p.get("merged_at"))
                if merged_dt is not None and (eff_now - merged_dt).total_seconds() < 900:
                    continue
                mc = str(p.get("merge_commit_sha") or "").strip().lower()
                pr_no = p.get("number")
                if mc not in seen_alg_merge_shas and (not isinstance(pr_no, int) or pr_no not in seen_alg_prs):
                    alg_missing_prs.append(
                        {"pr_number": pr_no, "merge_commit_sha": mc, "merged_at": p.get("merged_at"), "title": p.get("title")}
                    )
            if alg_missing_prs:
                alg_ok = False
                alg_reason = f"missing_algorithm_ledger_events_gt15m:{len(alg_missing_prs)}"
                rec_run = _check_latest_run(http, ENGINE_REPO, "reconcile-submissions.yml", engine_token, eff_now)
                alg_recovery = _maybe_dispatch(
                    http,
                    repo=ENGINE_REPO,
                    workflow_file="reconcile-submissions.yml",
                    token=engine_token,
                    run_info=rec_run,
                    cooldown_seconds=cooldown_seconds,
                    dry_run=dry_run,
                    reason=alg_reason,
                    inputs={"full_scan": "false"},
                )
                if alg_recovery["action"] in {"dispatched", "would_dispatch"}:
                    dispatches_triggered.append({"workflow": f"{ENGINE_REPO}/reconcile-submissions.yml", **alg_recovery})

    # 6. Optional read-only inventory & replenishment summary (zero extra HTTP calls).
    inventory_summary: dict[str, Any] | None = None
    try:
        from tools.inventory_replenishment import (
            CHALLENGES_DIR,
            GEN2_BACKLOG_PATH,
            GEN3_PORTFOLIO_PATH,
            HEADROOM_PATH,
            OPEN_RACES_PATH,
            compute_family_lifecycle,
            compute_inventory_report,
        )
        if OPEN_RACES_PATH.is_file():
            open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
            hr_doc = json.loads(HEADROOM_PATH.read_text(encoding="utf-8")) if HEADROOM_PATH.is_file() else None
            g2_doc = json.loads(GEN2_BACKLOG_PATH.read_text(encoding="utf-8")) if GEN2_BACKLOG_PATH.is_file() else None
            g3_doc = json.loads(GEN3_PORTFOLIO_PATH.read_text(encoding="utf-8")) if GEN3_PORTFOLIO_PATH.is_file() else None
            lifecycle = compute_family_lifecycle(
                open_doc,
                challenges_dir=CHALLENGES_DIR,
                gen2_backlog_doc=g2_doc,
                gen3_portfolio_doc=g3_doc,
            )
            inv_events: list[dict[str, Any]] | None = None
            if opt_merged_prs or alg_merged_prs:
                if ld_st == 200 and isinstance(ld_body, str):
                    parsed_ev: list[dict[str, Any]] = []
                    for line in ld_body.splitlines():
                        line = line.strip()
                        if not line:
                            continue
                        try:
                            obj = json.loads(line)
                            if isinstance(obj, dict):
                                parsed_ev.append(obj)
                        except json.JSONDecodeError:
                            continue
                    inv_events = parsed_ev
            inv_rep = compute_inventory_report(
                open_doc,
                headroom_doc=hr_doc,
                ledger_events=inv_events,
                reserve_families=lifecycle["counts"]["release_ready"],
                family_lifecycle=lifecycle["counts"],
                now_utc=eff_now,
            )
            inv = inv_rep["inventory"]
            inventory_summary = {
                "ok": True,
                "open_races": inv["open_races"],
                "total_open_cases": inv["total_open_cases"],
                "assignable_cases": inv["assignable_cases"],
                "verified_with_record": inv["verified_with_record"],
                "zero_incumbent_cases": inv["zero_incumbent_cases"],
                "fresh_ml_cases": inv["fresh_ml_cases"],
                "effective_remaining_cases": inv["effective_remaining_cases"],
                "reserve_families": inv["reserve_families"],
                "family_lifecycle": inv["family_lifecycle"],
                "replenishment_needed": inv_rep["replenishment_needed"],
                "alerts": inv_rep["alerts"],
            }
    except Exception as exc:
        inventory_summary = {"ok": False, "error": str(exc)}

    return {
        "ok": True,
        "checked_utc": eff_now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "dry_run": dry_run,
        "fail_closed_intact": True,
        "stale_after_seconds": stale_after_seconds,
        "moderation_freshness": {
            "last_scan_utc": am_last_scan,
            "age_seconds": am_age,
            "coverage_complete": am_cov,
            "pending_publication_count": pending_pub_count,
            "is_stale": am_stale,
            "reason": am_reason,
            "latest_run": am_run,
            "recovery": am_recovery,
        },
        "sweep_freshness": {
            "has_open_prs": has_open_prs,
            "age_seconds": sw_age,
            "is_stale": sw_stale,
            "reason": sw_reason,
            "latest_run": sw_run,
            "recovery": sw_recovery,
        },
        "queue_freshness": {
            "branch_http_status": q_st,
            "pending_ticket_count": pending_ticket_count,
            "latest_run": dr_run,
            "recovery": dr_recovery,
        },
        "community_snapshot_freshness": {
            "synced_utc": cs_synced,
            "age_seconds": cs_age,
            "is_stale": cs_stale,
            "reason": cs_reason,
            "latest_run": cs_run,
            "recovery": cs_recovery,
        },
        "rsi_publication_freshness": {
            "ok": rsi_ok,
            "reason": rsi_reason,
            "checked_merged_opt_prs": len(opt_merged_prs),
            "missing_ledger_prs": rsi_missing_prs,
        },
        "algorithm_publication_freshness": {
            "ok": alg_ok,
            "reason": alg_reason,
            "grace_seconds": 900,
            "checked_merged_alg_prs": len(alg_merged_prs),
            "missing_ledger_prs": alg_missing_prs,
            "recovery": alg_recovery,
        },
        "inventory_summary": inventory_summary,
        "dispatches_triggered": dispatches_triggered,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check RtZ pipeline freshness and trigger bounded recoveries.")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--stale-after-seconds", type=int, default=1800)
    parser.add_argument("--cooldown-seconds", type=int, default=600)
    parser.add_argument("--queue-cooldown-seconds", type=int, default=300)
    parser.add_argument("--pending-cooldown-seconds", type=int, default=180)
    parser.add_argument("--post-publication", action="store_true")
    args = parser.parse_args(argv)

    flagship_token = os.environ.get("FLAGSHIP_ACTIONS_TOKEN", "").strip()
    engine_token = os.environ.get("ENGINE_ACTIONS_TOKEN", "").strip() or os.environ.get("GITHUB_TOKEN", "").strip()

    report = check_pipeline_freshness(
        flagship_token=flagship_token,
        engine_token=engine_token,
        stale_after_seconds=args.stale_after_seconds,
        cooldown_seconds=args.cooldown_seconds,
        queue_cooldown_seconds=args.queue_cooldown_seconds,
        pending_cooldown_seconds=args.pending_cooldown_seconds,
        post_publication=bool(args.post_publication),
        dry_run=args.dry_run,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
