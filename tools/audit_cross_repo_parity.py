#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Audit 1-to-1 record parity across flagship main, competition-data ledger, snapshot, and live site."""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_FLAGSHIP_ROOT = REPO_ROOT.parent / "open-algorithm-agents"


def _git_show(repo: Path, spec: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), "show", spec], text=True)


def audit_parity(
    *,
    engine_root: Path = REPO_ROOT,
    flagship_root: Path = DEFAULT_FLAGSHIP_ROOT,
    check_live_url: bool = True,
) -> dict:
    # 1. Fetch latest refs safely (no checkout/branch change).
    subprocess.run(["git", "-C", str(engine_root), "fetch", "-q", "origin", "competition-data"], check=False)
    subprocess.run(["git", "-C", str(flagship_root), "fetch", "-q", "origin", "main"], check=False)

    # 2. Load competition-data ledger.
    ledger_raw = _git_show(engine_root, "origin/competition-data:events/ledger.jsonl")
    events = [json.loads(ln) for ln in ledger_raw.splitlines() if ln.strip()]
    plan_events = [e for e in events if e.get("type") == "plan_evaluated"]
    ev_id_counts = Counter(e.get("event_id") for e in plan_events)
    pr_counts = Counter(e.get("pr_number") for e in plan_events if e.get("pr_number") is not None)
    dup_event_ids = sorted(k for k, v in ev_id_counts.items() if v > 1)
    dup_pr_numbers = sorted(k for k, v in pr_counts.items() if v > 1)
    ledger_prs = set(pr_counts.keys())

    # 3. Load competition-data snapshot.
    snap = json.loads(_git_show(engine_root, "origin/competition-data:snapshots/public/snapshot.json"))
    entries = snap.get("entries") or []
    entry_ids = [e.get("id") for e in entries]
    dup_entry_ids = sorted(k for k, v in Counter(entry_ids).items() if v > 1)
    snap_prs = {int(e["issue_number"]) for e in entries if isinstance(e.get("issue_number"), int)}
    contributors = {
        c.get("owner_handle") or c.get("github_handle") or c.get("handle"): {
            "records": int(c.get("proved_steps") or 0) + int(c.get("lower_bound_steps") or 0),
            "proved_steps": int(c.get("proved_steps") or 0),
            "lower_bound_steps": int(c.get("lower_bound_steps") or 0),
            "points": int(c.get("total_points") if c.get("total_points") is not None else (c.get("points") or 0)),
        }
        for c in (snap.get("contributors") or [])
    }

    # 4. Count merged submission commits on flagship origin/main.
    log_out = subprocess.check_output(
        ["git", "-C", str(flagship_root), "log", "origin/main", "--first-parent", "--format=%s"],
        text=True,
    )
    import re

    merged_prs_main: set[int] = set()
    for subj in log_out.splitlines():
        if re.search(r"\]\s+[a-z0-9]", subj) or "submission" in subj.lower():
            m = re.search(r"\(#(\d+)\)\s*$", subj)
            if m:
                merged_prs_main.add(int(m.group(1)))
    # Check strictly by submissions/ commits for exact accuracy.
    sub_log = subprocess.check_output(
        ["git", "-C", str(flagship_root), "log", "origin/main", "--first-parent", "--format=%s", "--", "submissions/"],
        text=True,
    )
    sub_merged_prs: set[int] = set()
    for subj in sub_log.splitlines():
        m = re.search(r"\(#(\d+)\)\s*$", subj)
        if m:
            sub_merged_prs.add(int(m.group(1)))

    missing_from_ledger = sorted(sub_merged_prs - ledger_prs)
    extra_in_ledger = sorted(ledger_prs - sub_merged_prs)

    # 5. Live deployed website check.
    live_agent_txt_ok = None
    live_generated_at = None
    if check_live_url:
        try:
            with urllib.request.urlopen("https://racetozero.dev/agent.txt", timeout=15) as r:
                txt = r.read().decode("utf-8", errors="replace")
                live_agent_txt_ok = r.status == 200 and len(txt) > 1000
                for line in txt.splitlines():
                    if line.startswith("Snapshot generated_at:"):
                        live_generated_at = line.split(":", 1)[1].strip()
                        break
        except Exception as exc:
            live_agent_txt_ok = False
            live_generated_at = f"error:{exc}"

    return {
        "ok": len(dup_event_ids) == 0 and len(dup_pr_numbers) == 0 and len(dup_entry_ids) == 0,
        "flagship_merged_submission_prs": len(sub_merged_prs),
        "ledger_plan_evaluated_events": len(plan_events),
        "ledger_duplicate_event_ids": dup_event_ids,
        "ledger_duplicate_pr_numbers": dup_pr_numbers,
        "snapshot_entries": len(entries),
        "snapshot_duplicate_entry_ids": dup_entry_ids,
        "snapshot_generated_at": snap.get("generated_at"),
        "snapshot_contributors": contributors,
        "missing_from_ledger": missing_from_ledger,
        "extra_in_ledger": extra_in_ledger,
        "live_agent_txt_ok": live_agent_txt_ok,
        "live_agent_txt_generated_at": live_generated_at,
        "parity_exact": (
            len(missing_from_ledger) == 0
            and len(extra_in_ledger) == 0
            and len(plan_events) == len(entries)
            and len(dup_event_ids) == 0
            and len(dup_pr_numbers) == 0
            and len(dup_entry_ids) == 0
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit cross-repo competition data parity.")
    parser.add_argument("--engine-root", type=Path, default=REPO_ROOT)
    parser.add_argument("--flagship-root", type=Path, default=DEFAULT_FLAGSHIP_ROOT)
    parser.add_argument("--no-live", action="store_true")
    args = parser.parse_args(argv)
    report = audit_parity(
        engine_root=args.engine_root,
        flagship_root=args.flagship_root,
        check_live_url=not args.no_live,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
