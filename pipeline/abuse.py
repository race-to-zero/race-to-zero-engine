# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Durable rate limiting, deduplication, per-race quarantine isolation, and appeals."""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Mapping

from transparency.cas import canonical_json_bytes, sha256_bytes


class AbuseError(ValueError):
    """Raised on invalid abuse-controller inputs."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _atomic_write_json(path: Path, data: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2, sort_keys=True, ensure_ascii=False)
            fh.write("\n")
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


@dataclass(frozen=True)
class AppealRecord:
    """Append-only appeal entry (never auto-overturns security policy)."""

    appeal_id: str
    contributor_id: str
    race_id: str
    submission_sha256: str
    reason: str
    submitted_at: str
    status: str = "open"

    def to_dict(self) -> dict[str, Any]:
        return {
            "appeal_id": self.appeal_id,
            "contributor_id": self.contributor_id,
            "race_id": self.race_id,
            "submission_sha256": self.submission_sha256,
            "reason": self.reason,
            "submitted_at": self.submitted_at,
            "status": self.status,
        }


@dataclass(frozen=True)
class AbuseDecision:
    """Structured transparent screening decision."""

    accepted: bool
    reason_code: str
    detail: str
    canonical_sha256: str
    can_appeal: bool
    appeal_id: str | None = None
    quarantined_scope: str | None = None


class AbuseController:
    """Durable JSON-backed anti-abuse gate with per-race quarantine isolation."""

    def __init__(
        self,
        state_path: str | Path | None = None,
        *,
        max_submissions_per_contributor_race: int = 10,
        max_submissions_per_contributor: int = 20,
        max_submissions_per_race: int = 200,
        max_verify_compute_units: int = 1000,
        quarantine_burst_threshold: int = 10,
    ) -> None:
        self._state_path = Path(state_path) if state_path is not None else None
        self.max_submissions_per_contributor_race = max_submissions_per_contributor_race
        self.max_submissions_per_contributor = max_submissions_per_contributor
        self.max_submissions_per_race = max_submissions_per_race
        self.max_verify_compute_units = max_verify_compute_units
        self.quarantine_burst_threshold = quarantine_burst_threshold

        self._seen_shas: set[str] = set()
        self._contrib_race_counts: dict[str, int] = {}
        self._contrib_counts: dict[str, int] = {}
        self._race_counts: dict[str, int] = {}
        self._contrib_compute: dict[str, int] = {}
        self._quarantined_races: dict[str, str] = {}
        self._quarantined_contrib_race: dict[str, str] = {}
        self._appeals: list[AppealRecord] = []

        if self._state_path is not None and self._state_path.is_file():
            self._load()

    def _load(self) -> None:
        assert self._state_path is not None
        raw = json.loads(self._state_path.read_text(encoding="utf-8"))
        self._seen_shas = set(raw.get("seen_shas", []))
        self._contrib_race_counts = dict(raw.get("contrib_race_counts", {}))
        self._contrib_counts = dict(raw.get("contrib_counts", {}))
        self._race_counts = dict(raw.get("race_counts", {}))
        self._contrib_compute = dict(raw.get("contrib_compute", {}))
        self._quarantined_races = dict(raw.get("quarantined_races", {}))
        self._quarantined_contrib_race = dict(raw.get("quarantined_contrib_race", {}))
        self._appeals = [
            AppealRecord(**item) for item in raw.get("appeals", [])
        ]

    def _persist(self) -> None:
        if self._state_path is None:
            return
        _atomic_write_json(
            self._state_path,
            {
                "seen_shas": sorted(self._seen_shas),
                "contrib_race_counts": dict(sorted(self._contrib_race_counts.items())),
                "contrib_counts": dict(sorted(self._contrib_counts.items())),
                "race_counts": dict(sorted(self._race_counts.items())),
                "contrib_compute": dict(sorted(self._contrib_compute.items())),
                "quarantined_races": dict(sorted(self._quarantined_races.items())),
                "quarantined_contrib_race": dict(sorted(self._quarantined_contrib_race.items())),
                "appeals": [a.to_dict() for a in self._appeals],
            },
        )

    def quarantine_race(self, race_id: str, *, reason: str) -> None:
        self._quarantined_races[race_id] = reason.strip()[:256]
        self._persist()

    def is_race_quarantined(self, race_id: str) -> bool:
        return race_id in self._quarantined_races

    def screen_submission(
        self,
        *,
        contributor_id: str,
        race_id: str,
        payload: bytes | str | Mapping[str, Any],
        estimated_compute_units: int = 10,
        malicious: bool = False,
    ) -> AbuseDecision:
        if not contributor_id.strip() or not race_id.strip():
            raise AbuseError("contributor_id and race_id must be non-empty.")
        if isinstance(estimated_compute_units, bool) or not isinstance(estimated_compute_units, int) or estimated_compute_units < 0:
            raise AbuseError("estimated_compute_units must be a non-negative integer.")

        cid = contributor_id.strip()
        rid = race_id.strip()
        cr_key = f"{cid}::{rid}"

        if isinstance(payload, bytes):
            canon_sha = sha256_bytes(payload)
        elif isinstance(payload, str):
            canon_sha = sha256_bytes(payload.encode("utf-8"))
        else:
            canon_sha = sha256_bytes(canonical_json_bytes(dict(payload)))

        if malicious:
            self._quarantined_contrib_race[cr_key] = "malicious_payload_detected"
            self._persist()
            return AbuseDecision(
                accepted=False,
                reason_code="quarantined_malicious_payload",
                detail=f"Quarantined {cid!r} on race {rid!r} without affecting other races.",
                canonical_sha256=canon_sha,
                can_appeal=True,
                quarantined_scope=cr_key,
            )

        if rid in self._quarantined_races:
            return AbuseDecision(
                accepted=False,
                reason_code="race_quarantined",
                detail=f"Race {rid!r} is quarantined: {self._quarantined_races[rid]}",
                canonical_sha256=canon_sha,
                can_appeal=True,
                quarantined_scope=f"race::{rid}",
            )

        if cr_key in self._quarantined_contrib_race:
            return AbuseDecision(
                accepted=False,
                reason_code="contributor_race_quarantined",
                detail=(
                    f"Contributor {cid!r} is quarantined on race {rid!r} "
                    f"({self._quarantined_contrib_race[cr_key]}); unrelated races remain open."
                ),
                canonical_sha256=canon_sha,
                can_appeal=True,
                quarantined_scope=cr_key,
            )

        if canon_sha in self._seen_shas:
            return AbuseDecision(
                accepted=False,
                reason_code="duplicate_canonical_sha256",
                detail="Identical canonical submission SHA-256 already seen.",
                canonical_sha256=canon_sha,
                can_appeal=False,
            )

        cr_count = self._contrib_race_counts.get(cr_key, 0)
        if cr_count + 1 > self.max_submissions_per_contributor_race:
            self._quarantined_contrib_race[cr_key] = "per_race_burst_limit_exceeded"
            self._persist()
            return AbuseDecision(
                accepted=False,
                reason_code="per_race_rate_limit_quarantine",
                detail=(
                    f"Contributor {cid!r} exceeded per-race limit ({self.max_submissions_per_contributor_race}) "
                    f"on {rid!r}; quarantined on {rid!r} only."
                ),
                canonical_sha256=canon_sha,
                can_appeal=True,
                quarantined_scope=cr_key,
            )

        c_count = self._contrib_counts.get(cid, 0)
        if c_count + 1 > self.max_submissions_per_contributor:
            return AbuseDecision(
                accepted=False,
                reason_code="contributor_rate_limit_exceeded",
                detail=f"Contributor {cid!r} reached window limit {self.max_submissions_per_contributor}.",
                canonical_sha256=canon_sha,
                can_appeal=True,
            )

        r_count = self._race_counts.get(rid, 0)
        if r_count + 1 > self.max_submissions_per_race:
            return AbuseDecision(
                accepted=False,
                reason_code="race_rate_limit_exceeded",
                detail=f"Race {rid!r} reached window limit {self.max_submissions_per_race}.",
                canonical_sha256=canon_sha,
                can_appeal=True,
            )

        used_units = self._contrib_compute.get(cid, 0)
        if used_units + estimated_compute_units > self.max_verify_compute_units:
            return AbuseDecision(
                accepted=False,
                reason_code="compute_budget_exceeded",
                detail=(
                    f"Contributor {cid!r} compute budget exceeded "
                    f"({used_units}+{estimated_compute_units} > {self.max_verify_compute_units})."
                ),
                canonical_sha256=canon_sha,
                can_appeal=True,
            )

        self._seen_shas.add(canon_sha)
        self._contrib_race_counts[cr_key] = cr_count + 1
        self._contrib_counts[cid] = c_count + 1
        self._race_counts[rid] = r_count + 1
        self._contrib_compute[cid] = used_units + estimated_compute_units
        self._persist()

        return AbuseDecision(
            accepted=True,
            reason_code="accepted",
            detail="Passed rate limits, deduplication, and quarantine isolation.",
            canonical_sha256=canon_sha,
            can_appeal=False,
        )

    def file_appeal(
        self,
        *,
        contributor_id: str,
        race_id: str,
        submission_sha256: str,
        reason: str,
    ) -> AppealRecord:
        if not contributor_id.strip() or not race_id.strip() or not reason.strip():
            raise AbuseError("contributor_id, race_id, and reason must be non-empty.")
        record = AppealRecord(
            appeal_id=f"AUTO-APPEAL-{len(self._appeals) + 1:05d}",
            contributor_id=contributor_id.strip(),
            race_id=race_id.strip(),
            submission_sha256=submission_sha256,
            reason=reason.strip()[:1000],
            submitted_at=_utc_now(),
            status="open",
        )
        self._appeals.append(record)
        self._persist()
        return record

    def list_appeals(self) -> tuple[AppealRecord, ...]:
        return tuple(self._appeals)
