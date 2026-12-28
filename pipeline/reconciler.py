# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic, zero-LLM acceptance, atomic batch commit, and recovery reconciliation."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import tempfile
from typing import Any, Mapping, Sequence

from transparency.recovery import reconstruct_clean_state_after_recovery

from .boundaries import (
    BOT_DATA_PUBLISHER,
    BotRole,
    validate_publication_changeset,
)


class ReconciliationError(ValueError):
    """Raised when zero-LLM, formal-proof, or atomic-commit invariants fail."""


def assert_no_llm_acceptance(decision_meta: Mapping[str, Any]) -> None:
    """Enforce zero-LLM acceptance: `llm_judgement_used` must be strictly False."""
    if not isinstance(decision_meta, Mapping):
        raise ReconciliationError("decision_meta must be a mapping.")
    val = decision_meta.get("llm_judgement_used", False)
    if val is not False:
        raise ReconciliationError(
            "Zero-LLM invariant violated: llm_judgement_used must be strictly False "
            "for acceptance decisions."
        )


def assert_formal_proof_evidence(
    receipt: Mapping[str, Any],
    canonical_sha256: str,
) -> None:
    """Enforce `worker_agreement_is_not_proof`.

    Multiple workers agreeing on a lower cost WITHOUT `proof_verified is True`
    AND `formal_replay_digest == canonical_sha256` are ALWAYS rejected.
    """
    if not isinstance(receipt, Mapping):
        raise ReconciliationError("Verification receipt must be a mapping.")
    assert_no_llm_acceptance(receipt)
    if receipt.get("proof_verified") is not True:
        raise ReconciliationError(
            "worker_agreement_is_not_proof: formal verification receipt must set "
            "proof_verified=True (worker agreement alone never establishes correctness)."
        )
    digest = receipt.get("formal_replay_digest")
    if not isinstance(digest, str) or digest != canonical_sha256:
        raise ReconciliationError(
            f"worker_agreement_is_not_proof: formal_replay_digest {digest!r} does not "
            f"match canonical submission SHA-256 {canonical_sha256!r}."
        )


def order_events_deterministically(
    events: Sequence[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Order concurrent events deterministically by `(seq, timestamp_utc, canonical_sha256)`."""
    return [
        dict(ev)
        for ev in sorted(
            events,
            key=lambda e: (
                int(e.get("seq", 0)),
                str(e.get("timestamp_utc", "")),
                str(e.get("canonical_sha256", e.get("content_sha256", ""))),
            ),
        )
    ]


def reconcile_records(
    candidates: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Deterministically reconcile candidate proof records and GPU timing observations.

    - Strict integer reduction updates incumbent; ties preserve earlier entry.
    - GPU timings remain separate `T0`–`T3` empirical observations (`work_record_awarded=False`).
    - Any candidate lacking formal proof or using LLM judgement is rejected!
    """
    ordered = order_events_deterministically(candidates)
    incumbents: dict[str, dict[str, Any]] = {}
    accepted_records: list[dict[str, Any]] = []
    rejected_candidates: list[dict[str, Any]] = []
    gpu_timings: list[dict[str, Any]] = []

    for item in ordered:
        kind = item.get("kind", "proof_candidate")
        if kind == "gpu_timing":
            gpu_timings.append({
                "discovery_id": item.get("discovery_id"),
                "race_id": item.get("race_id"),
                "evidence_level": item.get("evidence_level", "T0"),
                "median_speedup": item.get("median_speedup"),
                "work_record_awarded": False,
            })
            continue

        canon_sha = str(item.get("canonical_sha256", ""))
        try:
            assert_no_llm_acceptance(item)
            assert_formal_proof_evidence(item, canon_sha)
        except ReconciliationError as exc:
            rejected_candidates.append({
                "discovery_id": item.get("discovery_id"),
                "canonical_sha256": canon_sha,
                "reason": str(exc),
            })
            continue

        cost = item.get("cost")
        race_id = str(item.get("race_id", ""))
        spec_ver = int(item.get("spec_version", 1))
        if isinstance(cost, bool) or not isinstance(cost, int) or cost < 0 or not race_id:
            rejected_candidates.append({
                "discovery_id": item.get("discovery_id"),
                "canonical_sha256": canon_sha,
                "reason": "Invalid integer cost or missing race_id.",
            })
            continue

        key = f"{race_id}:v{spec_ver}"
        cur = incumbents.get(key)
        is_new_record = cur is None or cost < cur["cost"]
        rec = {
            "discovery_id": item.get("discovery_id"),
            "race_id": race_id,
            "spec_version": spec_ver,
            "cost": cost,
            "seq": int(item.get("seq", 0)),
            "timestamp_utc": str(item.get("timestamp_utc", "")),
            "canonical_sha256": canon_sha,
            "formal_replay_digest": item["formal_replay_digest"],
            "decision": "accepted_record" if is_new_record else "accepted_non_improving_tie_or_higher",
        }
        accepted_records.append(rec)
        if is_new_record:
            incumbents[key] = rec

    return {
        "incumbents": incumbents,
        "accepted_records": accepted_records,
        "rejected_candidates": rejected_candidates,
        "gpu_timings": gpu_timings,
        "llm_judgement_used": False,
    }


def commit_data_batch_atomically(
    root_dir: str | Path,
    changes: Mapping[str, bytes | str],
    *,
    actor_role: BotRole = BOT_DATA_PUBLISHER,
    max_batch_files: int = 50,
    inject_failure_after: int | None = None,
) -> dict[str, Any]:
    """Validate and atomically commit a data-only batch with full rollback on failure.

    Idempotent: re-committing identical bytes succeeds cleanly without duplicating state.
    """
    base = Path(root_dir)
    base.mkdir(parents=True, exist_ok=True)
    check = validate_publication_changeset(
        changes,
        actor_role=actor_role,
        repo_root=base,
        max_batch_files=max_batch_files,
    )
    if not check["ok"]:
        return {"committed": False, **check}

    # Stage all files inside a temporary directory and keep backups for exact rollback.
    stage_dir = Path(tempfile.mkdtemp(dir=str(base), prefix=".rtz_stage_"))
    backup_dir = Path(tempfile.mkdtemp(dir=str(base), prefix=".rtz_backup_"))
    applied: list[tuple[Path, Path | None, bool]] = []  # (dest, backup_path, existed)
    created_dirs: list[Path] = []

    try:
        items = sorted(changes.items(), key=lambda kv: kv[0])
        for rel_path, payload in items:
            raw = payload.encode("utf-8") if isinstance(payload, str) else bytes(payload)
            staged_file = stage_dir / rel_path
            staged_file.parent.mkdir(parents=True, exist_ok=True)
            with staged_file.open("wb") as fh:
                fh.write(raw)
                fh.flush()
                os.fsync(fh.fileno())

        for idx, (rel_path, _) in enumerate(items):
            dest = base / rel_path
            staged_file = stage_dir / rel_path
            existed = dest.exists()
            backup_path: Path | None = None
            if existed:
                backup_path = backup_dir / rel_path
                backup_path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(dest, backup_path)
            else:
                # Track newly created parent directories for rollback cleanup.
                p = dest.parent
                to_track: list[Path] = []
                while p != base and not p.exists():
                    to_track.append(p)
                    p = p.parent
                dest.parent.mkdir(parents=True, exist_ok=True)
                created_dirs.extend(to_track)
            if inject_failure_after is not None and idx == inject_failure_after:
                raise RuntimeError(f"Injected mid-publish failure at index {idx} ({rel_path}).")
            os.replace(staged_file, dest)
            applied.append((dest, backup_path, existed))

        return {
            "committed": True,
            "ok": True,
            "validated_paths": check["validated_paths"],
            "rejected_paths": [],
            "reasons": {},
        }
    except Exception as exc:
        # Roll back every replaced/created file in reverse order.
        for dest, backup_path, existed in reversed(applied):
            try:
                if existed and backup_path is not None and backup_path.is_file():
                    os.replace(backup_path, dest)
                elif not existed and dest.exists():
                    dest.unlink()
            except OSError:
                pass
        for d in sorted(created_dirs, key=lambda p: len(p.parts), reverse=True):
            try:
                d.rmdir()
            except OSError:
                pass
        return {
            "committed": False,
            "ok": False,
            "rolled_back": True,
            "error": str(exc),
            "validated_paths": [],
            "rejected_paths": [],
            "reasons": {"commit": str(exc)},
        }
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)
        shutil.rmtree(backup_dir, ignore_errors=True)


def rebuild_state_from_events(events: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Rebuild active incumbents & leaderboard via `transparency.recovery`."""
    return reconstruct_clean_state_after_recovery(events)
