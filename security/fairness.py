# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Fairness, rate-limiting, deduplication, DRR queue scheduling, and appeals."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Mapping

from transparency.cas import canonical_json_bytes, sha256_bytes


class FairnessError(ValueError):
    """Raised on invalid fairness gate or appeal configuration."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _canon_sha(payload: bytes | str | Mapping[str, Any]) -> str:
    if isinstance(payload, bytes):
        return sha256_bytes(payload)
    if isinstance(payload, str):
        return sha256_bytes(payload.encode("utf-8"))
    return sha256_bytes(canonical_json_bytes(dict(payload)))


@dataclass(frozen=True)
class SubmissionDecision:
    """Transparent structured admission/rejection decision."""

    accepted: bool
    status: str
    reason_code: str
    explanation: str
    canonical_sha256: str
    progressive_review_required: bool
    remaining_submissions: int
    remaining_compute_units: int


@dataclass(frozen=True)
class AppealRecord:
    """Append-only appeal record for transparent review of rejected submissions."""

    appeal_id: str
    submission_sha256: str
    contributor_id: str
    reason: str
    submitted_at: str
    status: str = "open"
    resolution_note: str | None = None


class ContributionFairnessGate:
    """Per-contributor submission/compute budget, dedup, progressive review & appeals."""

    def __init__(
        self,
        *,
        max_submissions_per_window: int = 20,
        max_verify_compute_units: int = 1000,
        expensive_threshold_units: int = 200,
        max_single_submission_units: int = 500,
    ) -> None:
        if max_submissions_per_window < 1 or max_verify_compute_units < 1:
            raise FairnessError("Budgets must be positive integers.")
        if max_single_submission_units < 1 or expensive_threshold_units < 1:
            raise FairnessError("Compute thresholds must be positive integers.")
        self.max_submissions_per_window = max_submissions_per_window
        self.max_verify_compute_units = max_verify_compute_units
        self.expensive_threshold_units = expensive_threshold_units
        self.max_single_submission_units = max_single_submission_units

        self._seen_shas: set[str] = set()
        self._submissions_used: dict[str, int] = {}
        self._compute_used: dict[str, int] = {}
        self._appeals: list[AppealRecord] = []

    def evaluate_submission(
        self,
        contributor_id: str,
        payload_or_sha: bytes | str | Mapping[str, Any],
        *,
        estimated_compute_units: int,
    ) -> SubmissionDecision:
        if not isinstance(contributor_id, str) or not contributor_id.strip():
            raise FairnessError("contributor_id must be a non-empty string.")
        if (
            isinstance(estimated_compute_units, bool)
            or not isinstance(estimated_compute_units, int)
            or estimated_compute_units < 0
        ):
            raise FairnessError("estimated_compute_units must be a non-negative integer.")

        cid = contributor_id.strip()
        canon_sha = (
            payload_or_sha
            if isinstance(payload_or_sha, str)
            and len(payload_or_sha) == 64
            and all(ch in "0123456789abcdef" for ch in payload_or_sha)
            else _canon_sha(payload_or_sha)
        )
        used_subs = self._submissions_used.get(cid, 0)
        used_units = self._compute_used.get(cid, 0)
        rem_subs = max(0, self.max_submissions_per_window - used_subs)
        rem_units = max(0, self.max_verify_compute_units - used_units)

        if canon_sha in self._seen_shas:
            return SubmissionDecision(
                accepted=False,
                status="rejected",
                reason_code="duplicate_canonical_sha256",
                explanation="Identical canonical submission SHA-256 was already queued or evaluated.",
                canonical_sha256=canon_sha,
                progressive_review_required=False,
                remaining_submissions=rem_subs,
                remaining_compute_units=rem_units,
            )

        if estimated_compute_units > self.max_single_submission_units:
            return SubmissionDecision(
                accepted=False,
                status="rejected",
                reason_code="single_submission_cost_exceeded",
                explanation=(
                    f"Estimated verification cost {estimated_compute_units} exceeds "
                    f"per-submission ceiling {self.max_single_submission_units}."
                ),
                canonical_sha256=canon_sha,
                progressive_review_required=True,
                remaining_submissions=rem_subs,
                remaining_compute_units=rem_units,
            )

        if used_subs + 1 > self.max_submissions_per_window:
            return SubmissionDecision(
                accepted=False,
                status="rejected",
                reason_code="submission_quota_exceeded",
                explanation=(
                    f"Contributor {cid!r} reached max_submissions_per_window="
                    f"{self.max_submissions_per_window}."
                ),
                canonical_sha256=canon_sha,
                progressive_review_required=False,
                remaining_submissions=0,
                remaining_compute_units=rem_units,
            )

        if used_units + estimated_compute_units > self.max_verify_compute_units:
            return SubmissionDecision(
                accepted=False,
                status="rejected",
                reason_code="verification_compute_budget_exceeded",
                explanation=(
                    f"Contributor {cid!r} would exceed max_verify_compute_units="
                    f"{self.max_verify_compute_units} ({used_units}+{estimated_compute_units})."
                ),
                canonical_sha256=canon_sha,
                progressive_review_required=True,
                remaining_submissions=rem_subs,
                remaining_compute_units=rem_units,
            )

        self._seen_shas.add(canon_sha)
        self._submissions_used[cid] = used_subs + 1
        self._compute_used[cid] = used_units + estimated_compute_units
        prog_review = estimated_compute_units >= self.expensive_threshold_units

        return SubmissionDecision(
            accepted=True,
            status="queued_progressive_review" if prog_review else "accepted",
            reason_code="progressive_review_flagged" if prog_review else "within_budget",
            explanation=(
                f"Accepted, flagged for progressive human review (cost={estimated_compute_units} >= "
                f"threshold={self.expensive_threshold_units})."
                if prog_review
                else "Submission accepted within per-contributor fairness budget."
            ),
            canonical_sha256=canon_sha,
            progressive_review_required=prog_review,
            remaining_submissions=self.max_submissions_per_window - self._submissions_used[cid],
            remaining_compute_units=self.max_verify_compute_units - self._compute_used[cid],
        )

    def file_appeal(
        self,
        contributor_id: str,
        submission_sha256: str,
        reason: str,
    ) -> AppealRecord:
        if not contributor_id.strip() or not reason.strip():
            raise FairnessError("contributor_id and reason must be non-empty.")
        appeal = AppealRecord(
            appeal_id=f"APPEAL-{len(self._appeals) + 1:05d}",
            submission_sha256=submission_sha256,
            contributor_id=contributor_id.strip(),
            reason=reason.strip()[:1000],
            submitted_at=_utc_now(),
        )
        self._appeals.append(appeal)
        return appeal

    def list_appeals(self) -> tuple[AppealRecord, ...]:
        return tuple(self._appeals)


class FairQueueScheduler:
    """Deficit Round-Robin (DRR) queue preventing one contributor from starving others."""

    def __init__(self, *, quantum: int = 100) -> None:
        if quantum < 1:
            raise FairnessError("quantum must be >= 1.")
        self.quantum = quantum
        self._queues: dict[str, deque[dict[str, Any]]] = {}
        self._deficits: dict[str, int] = {}
        self._active_order: deque[str] = deque()

    def enqueue(self, contributor_id: str, item_id: str, *, cost_units: int = 10) -> None:
        if not contributor_id.strip() or not item_id.strip():
            raise FairnessError("contributor_id and item_id must be non-empty.")
        if cost_units < 1:
            raise FairnessError("cost_units must be >= 1.")
        cid = contributor_id.strip()
        if cid not in self._queues:
            self._queues[cid] = deque()
            self._deficits[cid] = 0
        was_empty = len(self._queues[cid]) == 0
        self._queues[cid].append({
            "contributor_id": cid,
            "item_id": item_id,
            "cost_units": cost_units,
        })
        if was_empty:
            self._active_order.append(cid)

    def dequeue_next(self) -> dict[str, Any] | None:
        """Serve next eligible item using DRR across active contributors."""
        if not self._active_order:
            return None
        # Bound loop iterations in case every item exceeds a single quantum.
        while self._active_order:
            cid = self._active_order.popleft()
            q = self._queues[cid]
            if not q:
                self._deficits[cid] = 0
                continue
            self._deficits[cid] += self.quantum
            head = q[0]
            if head["cost_units"] <= self._deficits[cid]:
                item = q.popleft()
                self._deficits[cid] -= item["cost_units"]
                if q:
                    self._active_order.append(cid)
                else:
                    self._deficits[cid] = 0
                return item
            self._active_order.append(cid)
        return None
