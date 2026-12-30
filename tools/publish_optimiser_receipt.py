#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Verify a signed empirical RSI@home receipt and append archive events to ledger.jsonl.

Strictly isolated from Level 1 algorithm records (`plan_evaluated`) and points:
appends ONLY `optimiser_registered` and `optimiser_evaluated` events with
`proof_verified=False`, `eligible_for_algorithm_record=False`, and
`autonomous_production_promotion_allowed=False`.

Alpha-r3 integrity guarantees:
  - Recomputes and verifies canonical `receipt_sha256` via `compute_receipt_sha256`.
  - Validates hybrid Ed25519 + ML-DSA-65 signature against committed keyring.
  - Separates idempotent publication replay (exact same `receipt_sha256` returns
    `already_present=True`) from statistical selection retries (different
    `receipt_sha256` for the same `(pr_number, pr_head_sha)` is REJECTED unless
    `evaluation_purpose == "explicit_reevaluation"` with a declared reason).
  - Re-checks the live active competitive incumbent immediately before accepting
    `advances_incumbent=True` (`classification == "confirmed_improvement"`),
    rejecting stale concurrent promotions deterministically.
"""

from __future__ import annotations

import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
from typing import Any

from optimisers.acceptance import (
    CLASSIFICATIONS,
    compute_receipt_sha256,
    load_ledger_events,
    load_rsi_contracts,
    resolve_race_incumbent,
)
from transparency.signing import load_keyring, verify_receipt_signature

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_KEYRING_PATH = REPO_ROOT / "transparency" / "keyring.json"

_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_SHA64_RE = re.compile(r"^[0-9a-f]{64}$")
_OPT_RACE_RE = re.compile(r"^OPT-0[1-5]$")
_SUB_ID_RE = re.compile(r"^[a-z0-9][a-z0-9._-]{1,95}$")
_ALLOWED_PURPOSES: frozenset[str] = frozenset({
    "initial_pr_evaluation",
    "explicit_reevaluation",
})


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def _now_utc() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def verify_and_append_optimiser_receipt(
    *,
    pr_number: str | int,
    pr_head_sha: str,
    merge_commit_sha: str,
    submission_id: str,
    race_id: str,
    spec_version: str | int,
    receipt_json_b64: str,
    owner_id: int | None = None,
    owner_handle: str | None = None,
    ledger_path: Path = DEFAULT_LEDGER_PATH,
    keyring_path: Path = DEFAULT_KEYRING_PATH,
    submissions_root: Path | None = None,
    recorded_at: str | None = None,
) -> dict[str, Any]:
    pr_num = int(str(pr_number).strip())
    if pr_num < 1:
        raise ValueError(f"Invalid pr_number: {pr_number!r}")
    head_sha = str(pr_head_sha).strip().lower()
    merge_sha = str(merge_commit_sha).strip().lower()
    if not _SHA40_RE.fullmatch(head_sha) or not _SHA40_RE.fullmatch(merge_sha):
        raise ValueError("pr_head_sha and merge_commit_sha must be 40-char lowercase hex.")
    rid = str(race_id).strip().upper()
    if not _OPT_RACE_RE.fullmatch(rid):
        raise ValueError(f"Invalid RSI@home race_id: {race_id!r} (expected OPT-01..OPT-05).")
    sv = int(str(spec_version).strip())
    if sv < 1:
        raise ValueError(f"Invalid spec_version: {spec_version!r}")
    sub_id = str(submission_id).strip()
    if not _SUB_ID_RE.fullmatch(sub_id):
        raise ValueError(f"Invalid submission_id: {submission_id!r}")

    raw_bytes = base64.b64decode(receipt_json_b64.strip().encode("ascii"), validate=True)
    receipt = json.loads(raw_bytes.decode("utf-8"))
    if not isinstance(receipt, dict):
        raise ValueError("Empirical receipt must be a JSON object.")

    # Hard policy invariants: empirical archive receipt may NEVER masquerade as Level 1 proof.
    if receipt.get("schema_version") != "rtz-optimiser-eval-receipt-v1":
        raise ValueError(f"Unexpected schema_version: {receipt.get('schema_version')!r}")
    if receipt.get("dimension") != "optimiser_benchmark":
        raise ValueError(f"Unexpected dimension: {receipt.get('dimension')!r}")
    if receipt.get("proof_verified") is not False:
        raise ValueError("Empirical receipt must have proof_verified=False.")
    if receipt.get("eligible_for_algorithm_record") is not False:
        raise ValueError("Empirical receipt must have eligible_for_algorithm_record=False.")
    if receipt.get("autonomous_production_promotion_allowed") is not False:
        raise ValueError("Empirical receipt must have autonomous_production_promotion_allowed=False.")
    if receipt.get("eligible_for_research_archive") is False or receipt.get("accepted") is not True:
        raise ValueError("Refusing to archive non-accepted optimiser receipt.")
    if str(receipt.get("race_id") or "").upper() != rid or int(receipt.get("spec_version") or 0) != sv:
        raise ValueError("Receipt race/version does not match dispatch inputs.")
    if int(receipt.get("pr_number") or 0) != pr_num:
        raise ValueError("Receipt pr_number does not match dispatch input.")
    if str(receipt.get("pr_head_sha") or "").lower() != head_sha:
        raise ValueError("Receipt pr_head_sha does not match dispatch input.")

    # Recompute canonical receipt_sha256 over the full bound payload (fail closed on tamper).
    rec_digest = str(receipt.get("receipt_sha256") or "").lower()
    if not _SHA64_RE.fullmatch(rec_digest):
        raise ValueError("Missing or invalid receipt_sha256.")
    expected_digest = compute_receipt_sha256(receipt)
    if rec_digest != expected_digest:
        raise ValueError(f"Receipt digest mismatch: declared={rec_digest}, recomputed={expected_digest}")

    # Validate Alpha-r3 classification & bound provenance fields when present (strict for v3 receipts).
    classification = str(receipt.get("classification") or "archived_inconclusive")
    if classification not in CLASSIFICATIONS or classification in ("rejected_invalid", "rejected_non_improving"):
        raise ValueError(f"Receipt classification {classification!r} is not archive-eligible.")
    advances_incumbent = bool(receipt.get("advances_incumbent", False))
    if advances_incumbent and classification != "confirmed_improvement":
        raise ValueError("Only classification='confirmed_improvement' may advance the competitive incumbent.")
    if classification == "confirmed_improvement" and not advances_incumbent:
        advances_incumbent = True

    eval_purpose = str(receipt.get("evaluation_purpose") or "initial_pr_evaluation")
    if eval_purpose not in _ALLOWED_PURPOSES:
        raise ValueError(f"Unsupported evaluation_purpose: {eval_purpose!r}")
    if eval_purpose == "explicit_reevaluation" and not str(receipt.get("reevaluation_reason") or "").strip():
        raise ValueError("explicit_reevaluation receipts must declare a non-empty reevaluation_reason.")

    # Require bound provenance fields on Alpha-r3 receipts.
    if receipt.get("contract_revision") == "alpha-r3":
        for req_key in (
            "contract_sha256",
            "evaluator_commit_sha",
            "evaluation_id",
            "incumbent_id",
            "incumbent_sbean_sha256",
            "suite_digest",
            "confirmation_salt_sha256",
            "paired_statistics",
        ):
            if not receipt.get(req_key):
                raise ValueError(f"Alpha-r3 receipt missing required bound field: {req_key}")

    # Verify cryptographic hybrid PQ signature against committed keyring.
    keyring = load_keyring(keyring_path)
    sig_ok, sig_err = verify_receipt_signature(receipt, keyring, required_role="verifier")
    if not sig_ok:
        raise ValueError(f"Invalid empirical receipt signature: {sig_err}")

    events = load_ledger_events(ledger_path)
    opt_id = f"{rid.lower()}-{sub_id}"
    eval_id = str(receipt.get("evaluation_id") or f"opt-eval-pr{pr_num}-{head_sha[:12]}")

    # Idempotent replay check & anti-selection guard against silent re-rolls.
    for ev in events:
        if ev.get("type") != "optimiser_evaluated":
            continue
        if int(ev.get("pr_number") or 0) == pr_num and str(ev.get("pr_head_sha") or "").lower() == head_sha:
            if str(ev.get("receipt_sha256") or "").lower() == rec_digest:
                return {
                    "ok": True,
                    "optimiser_id": opt_id,
                    "evaluation_id": eval_id,
                    "classification": classification,
                    "advances_incumbent": advances_incumbent,
                    "appended_event_ids": [],
                    "already_present": True,
                    "proof_verified": False,
                    "eligible_for_algorithm_record": False,
                }
            if eval_purpose != "explicit_reevaluation":
                raise ValueError(
                    f"PR #{pr_num} ({head_sha[:12]}) already has archived receipt "
                    f"{ev.get('receipt_sha256')}; refusing silent replacement with {rec_digest} "
                    f"(use evaluation_purpose='explicit_reevaluation' with declared reason)."
                )

    # Live incumbent check immediately before publishing a confirmed competitive promotion.
    contracts, _ = load_rsi_contracts()
    if advances_incumbent:
        live_inc = resolve_race_incumbent(
            events, rid, sv, submissions_root=submissions_root, contracts=contracts
        )
        rec_inc_id = str(receipt.get("incumbent_id") or receipt.get("incumbent_name") or "")
        rec_inc_sha = str(receipt.get("incumbent_sbean_sha256") or "").lower()
        if rec_inc_id != live_inc["incumbent_id"]:
            raise ValueError(
                f"Stale incumbent rejected: receipt compared against {rec_inc_id!r}, "
                f"but live incumbent is {live_inc['incumbent_id']!r}."
            )
        if rec_inc_sha and rec_inc_sha != str(live_inc["sbean_sha256"]).lower():
            raise ValueError(
                f"Stale incumbent SHA-256 rejected: receipt={rec_inc_sha}, live={live_inc['sbean_sha256']}"
            )

    ts = recorded_at or _now_utc()
    reg_event_id = f"opt-reg-pr{pr_num}-{head_sha[:12]}"
    eval_event_id = (
        f"opt-eval-pr{pr_num}-{head_sha[:12]}"
        if eval_purpose == "initial_pr_evaluation"
        else f"opt-eval-pr{pr_num}-{head_sha[:12]}-{rec_digest[:8]}"
    )
    existing_ids = {str(ev.get("event_id")) for ev in events if ev.get("event_id")}

    ec = receipt.get("eval_count_track") or {}
    wc = receipt.get("wall_clock_track") or {}
    ms = receipt.get("multi_seed_summary") or {}
    ps = receipt.get("paired_statistics") or {}
    appended: list[str] = []
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a", encoding="utf-8") as fh:
        if reg_event_id not in existing_ids:
            reg_ev = {
                "event_id": reg_event_id,
                "type": "optimiser_registered",
                "optimiser_id": opt_id,
                "label": str(receipt.get("optimiser_name") or opt_id),
                "parent_id": receipt.get("parent_id"),
                "generation": int(receipt.get("generation") or 1),
                "owner_id": owner_id,
                "owner_handle": owner_handle,
                "agent_name": receipt.get("agent_name"),
                "sbean_sha256": receipt.get("sbean_sha256"),
                "pr_number": pr_num,
                "merge_commit_sha": merge_sha,
                "recorded_at": ts,
            }
            fh.write(json.dumps(reg_ev, sort_keys=True, separators=(",", ":")) + "\n")
            appended.append(reg_event_id)

        if eval_event_id not in existing_ids:
            eval_ev = {
                "event_id": eval_event_id,
                "evaluation_id": eval_id,
                "evaluation_purpose": eval_purpose,
                "reevaluation_reason": receipt.get("reevaluation_reason"),
                "type": "optimiser_evaluated",
                "optimiser_id": opt_id,
                "race_id": rid,
                "spec_version": sv,
                "split": str(receipt.get("split") or "fresh_confirmation"),
                "contract_revision": receipt.get("contract_revision"),
                "contract_sha256": receipt.get("contract_sha256"),
                "evaluator_commit_sha": receipt.get("evaluator_commit_sha"),
                "verifier_commit_sha": receipt.get("verifier_commit_sha"),
                "sbean_sha256": receipt.get("sbean_sha256"),
                "parent_id": receipt.get("parent_id"),
                "generation": int(receipt.get("generation") or 1),
                "owner_id": owner_id,
                "owner_handle": owner_handle,
                "agent_name": receipt.get("agent_name"),
                "classification": classification,
                "advances_incumbent": advances_incumbent,
                "classification_reasons": receipt.get("classification_reasons") or [],
                "incumbent_id": receipt.get("incumbent_id") or receipt.get("incumbent_name"),
                "incumbent_sbean_sha256": receipt.get("incumbent_sbean_sha256"),
                "incumbent_generation": receipt.get("incumbent_generation"),
                "incumbent_mean_nauc": receipt.get("incumbent_mean_nauc"),
                "delta_vs_incumbent": receipt.get("delta_vs_incumbent"),
                "mean_nauc": ec.get("mean_nauc"),
                "median_nauc": ec.get("median_nauc"),
                "worst_family_nauc": ec.get("worst_family_nauc"),
                "final_norm_score": ec.get("mean_final_norm_score"),
                "ci95_low": ms.get("ci95_low"),
                "ci95_high": ms.get("ci95_high"),
                "paired_delta_ci95": ps.get("pair_ci95") or receipt.get("paired_delta_ci95"),
                "paired_delta_ci98": ps.get("pair_ci98"),
                "task_mean_ci95": ps.get("task_mean_ci95"),
                "cluster_ci95": ps.get("cluster_ci95"),
                "median_task_delta": ps.get("median_task_delta"),
                "worst_family_delta": ps.get("worst_family_delta"),
                "p_value_paired": ps.get("p_value_paired"),
                "cohens_d_paired": ps.get("cohens_d_paired"),
                "n_tasks": ps.get("n_tasks"),
                "n_pairs": ps.get("n_pairs"),
                "conventional_controls": receipt.get("conventional_controls") or {},
                "budget_evals": receipt.get("budget_evals"),
                "nauc_per_second": wc.get("nauc_per_second"),
                "total_wall_seconds": wc.get("total_wall_seconds"),
                "total_evals_consumed": ec.get("total_evals_consumed"),
                "total_inner_evals_used": ec.get("total_inner_evals_used", 0),
                "seeds": receipt.get("seeds") or [],
                "suite_digest": receipt.get("suite_digest"),
                "confirmation_salt_sha256": receipt.get("confirmation_salt_sha256"),
                "receipt_sha256": rec_digest,
                "receipt_payload_sha256": hashlib.sha256(_canonical_json_bytes(receipt)).hexdigest(),
                "convergence_curve": receipt.get("convergence_curve") or [],
                "pr_number": pr_num,
                "pr_head_sha": head_sha,
                "merge_commit_sha": merge_sha,
                "proof_verified": False,
                "eligible_for_algorithm_record": False,
                "recorded_at": ts,
            }
            fh.write(json.dumps(eval_ev, sort_keys=True, separators=(",", ":")) + "\n")
            appended.append(eval_event_id)

    return {
        "ok": True,
        "optimiser_id": opt_id,
        "evaluation_id": eval_id,
        "classification": classification,
        "advances_incumbent": advances_incumbent,
        "appended_event_ids": appended,
        "already_present": len(appended) == 0,
        "proof_verified": False,
        "eligible_for_algorithm_record": False,
    }
