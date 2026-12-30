#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Append-only Alpha-r3 classification reconciliation for historical RSI@home archive entries.

Preserves every original `optimiser_registered` and `optimiser_evaluated` event,
signature digest, attribution, and receipt link untouched. Appends idempotent
`optimiser_classification_reconciled` events reflecting the revised statistical
acceptance policy (`rtz-rsi-acceptance-v1`).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
from typing import Any

from optimisers.acceptance import load_ledger_events

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"

ALPHA_R3_HISTORICAL_RECONCILIATIONS: tuple[dict[str, Any], ...] = (
    {
        "event_id": "opt-reconcile-alpha-r3-pr1759",
        "type": "optimiser_classification_reconciled",
        "optimiser_id": "opt-01-opt01-small-scale-gauss-v1",
        "race_id": "OPT-01",
        "spec_version": 1,
        "pr_number": 1759,
        "previous_classification": "legacy_strict_mean_gt_incumbent",
        "new_classification": "archived_inconclusive",
        "advances_incumbent": False,
        "policy_version": "rtz-rsi-acceptance-v1",
        "historical_receipts": [
            {
                "role": "initial_pr_evaluation",
                "run_id": 52772413466,
                "receipt_sha256": "e10495a956e160250d9e4cf2c50f5490409413b4c6867b33d2937f75aca8056b",
                "candidate_mean_nauc": 0.336824,
                "incumbent_mean_nauc": 0.293135,
                "paired_delta": 0.043688,
                "paired_delta_ci95": [-0.022208, 0.103882],
            },
            {
                "role": "publication_recovery_reevaluation",
                "run_id": 52773656436,
                "receipt_sha256": "9f2ab7c5a4d99f337a6b3a257f9536ceb59f9717ef0d68673bcbde8fc995e210",
                "candidate_mean_nauc": 0.454976,
                "incumbent_mean_nauc": 0.417678,
                "paired_delta": 0.037298,
                "paired_delta_ci95": [-0.014221, 0.09095],
            },
        ],
        "reason": (
            "Both initial (run 52772413466, delta +0.043688, CI95 [-0.022208, +0.103882]) and "
            "reconciled (run 52773656436, delta +0.037298, CI95 [-0.014221, +0.090950]) receipts "
            "have paired 95% confidence intervals crossing zero under rtz-rsi-acceptance-v1. "
            "Retained in research archive with full attribution; does not advance competitive incumbent."
        ),
    },
    {
        "event_id": "opt-reconcile-alpha-r3-pr1762",
        "type": "optimiser_classification_reconciled",
        "optimiser_id": "opt-03-opt03-elitist-lowrate-cos-v1",
        "race_id": "OPT-03",
        "spec_version": 1,
        "pr_number": 1762,
        "previous_classification": "legacy_strict_mean_gt_incumbent",
        "new_classification": "archived_inconclusive",
        "advances_incumbent": False,
        "policy_version": "rtz-rsi-acceptance-v1",
        "historical_receipts": [
            {
                "role": "initial_pr_evaluation",
                "receipt_sha256": "74b2bc5730ee6ee1b1f11c57dc7f2d3d32f352a13e61b002c4845772f680a790",
                "candidate_mean_nauc": 0.506863,
                "incumbent_mean_nauc": 0.449339,
                "paired_delta": 0.057523,
                "paired_delta_ci95": [-0.002172, 0.119325],
            },
        ],
        "reason": (
            "Published receipt (delta +0.057523, CI95 [-0.002172, +0.119325]) has paired 95% "
            "confidence interval crossing zero under rtz-rsi-acceptance-v1. Retained in research "
            "archive with full attribution; does not advance competitive incumbent."
        ),
    },
)


def append_alpha_r3_reconciliations(
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    *,
    recorded_at: str | None = None,
) -> dict[str, Any]:
    ts = recorded_at or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    events = load_ledger_events(ledger_path)
    existing_ids = {str(ev.get("event_id")) for ev in events if ev.get("event_id")}
    present_opts = {
        str(ev.get("optimiser_id"))
        for ev in events
        if ev.get("type") in ("optimiser_registered", "optimiser_evaluated") and ev.get("optimiser_id")
    }
    appended: list[str] = []
    skipped_absent: list[str] = []
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a", encoding="utf-8") as fh:
        for row in ALPHA_R3_HISTORICAL_RECONCILIATIONS:
            if row["event_id"] in existing_ids:
                continue
            if row["optimiser_id"] not in present_opts:
                skipped_absent.append(row["optimiser_id"])
                continue
            rec = {**row, "recorded_at": ts}
            fh.write(json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n")
            appended.append(row["event_id"])
    return {
        "ok": True,
        "appended_event_ids": appended,
        "skipped_absent": skipped_absent,
        "already_present": len(appended) == 0 and not skipped_absent,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Append Alpha-r3 optimiser classification reconciliations.")
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    args = parser.parse_args(argv)
    out = append_alpha_r3_reconciliations(args.ledger)
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
