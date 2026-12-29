# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Canonical search-space status aggregation shared across engine, snapshot, and website.

Permanent principle:
    "The limitations of our verifier must never be mistaken for the limits of
    computation. When a search space is exhausted, investigate whether we have
    solved the problem or merely exhausted our representation of it."

Mirrors ``race-to-zero.github.io/src/lib/searchSpaceStatus.ts``.
"""

from __future__ import annotations

from typing import Mapping, Sequence

CANONICAL_SEARCH_SPACE_STATUSES: tuple[str, ...] = (
    "open",
    "partially_verifier_limited",
    "potentially_verifier_limited",
    "verifier_limited",
    "formally_optimal",
    "closed",
)

NON_BOT_ELIGIBLE_SEARCH_STATUSES: frozenset[str] = frozenset(
    {
        "verifier_limited",
        "formally_optimal",
        "globally_optimal",
        "closed",
    }
)


def is_case_bot_eligible(
    lifecycle_state: str | None,
    search_space_status: str | None,
) -> bool:
    """Return True iff bots/agents may target this case with algorithm search.

    Rule B: never direct bots/agents at proven optimal, verifier-limited,
    or closed cases/races.
    """
    life = str(lifecycle_state or "open").strip().lower()
    if life != "open":
        return False
    ss = normalize_search_space_status(search_space_status)
    return ss not in NON_BOT_ELIGIBLE_SEARCH_STATUSES


def normalize_search_space_status(raw: str | None) -> str:
    """Normalize a case or race search-space status into a canonical label."""
    if raw is None:
        return "open"
    s = str(raw).strip().lower()
    if not s:
        return "open"
    if s in ("globally_optimal", "formally_optimal"):
        return "formally_optimal"
    if s == "closed":
        return "closed"
    if s == "verifier_limited":
        return "verifier_limited"
    if s == "partially_verifier_limited":
        return "partially_verifier_limited"
    if s == "potentially_verifier_limited":
        return "potentially_verifier_limited"
    return "open"


def aggregate_search_space_status(case_statuses: Sequence[str | None]) -> str:
    """Aggregate per-case search-space statuses into one honest race-level status.

    Rules:
    - Empty input -> ``"open"``.
    - All ``closed`` -> ``"closed"``.
    - All ``formally_optimal`` (or legacy ``globally_optimal``) -> ``"formally_optimal"``.
    - All ``verifier_limited`` -> ``"verifier_limited"``.
    - Any ``open`` combined with ``verifier_limited``, ``partially_verifier_limited``,
      or ``potentially_verifier_limited`` -> ``"partially_verifier_limited"``.
      (Example: O02 with ``[open, verifier_limited, potentially_verifier_limited]``
      -> ``"partially_verifier_limited"``, never blanket ``"verifier_limited"``.)
    - Any ``partially_verifier_limited`` -> ``"partially_verifier_limited"``.
    - Any ``potentially_verifier_limited`` (with or without ``verifier_limited``)
      and no ``open`` -> ``"potentially_verifier_limited"``.
    - Any remaining ``verifier_limited`` -> ``"verifier_limited"``.
    - Mix of ``formally_optimal``/``closed`` with ``open`` -> ``"open"``, else ``"closed"``.
    """
    norm = [
        normalize_search_space_status(s)
        for s in case_statuses
        if isinstance(s, str) and s.strip()
    ]
    if not norm:
        return "open"

    if all(s == "closed" for s in norm):
        return "closed"
    if all(s == "formally_optimal" for s in norm):
        return "formally_optimal"
    if all(s == "verifier_limited" for s in norm):
        return "verifier_limited"

    has_open = "open" in norm
    has_limited = "verifier_limited" in norm or "partially_verifier_limited" in norm
    has_potential = "potentially_verifier_limited" in norm

    if has_open and (has_limited or has_potential):
        return "partially_verifier_limited"
    if "partially_verifier_limited" in norm:
        return "partially_verifier_limited"
    if has_potential:
        return "potentially_verifier_limited"
    if has_limited:
        return "verifier_limited"
    if "formally_optimal" in norm or "closed" in norm:
        return "open" if has_open else "closed"
    return "open"


def describe_search_space_status(
    race_id: str,
    case_statuses: Mapping[str, str | None],
) -> tuple[str, str | None]:
    """Return ``(aggregated_status, human_note_or_none)`` for a race's cases."""
    ordered = sorted(case_statuses.items())
    status = aggregate_search_space_status([st for _, st in ordered])
    open_cases = [cid for cid, st in ordered if normalize_search_space_status(st) == "open"]
    limited_cases = [
        cid for cid, st in ordered if normalize_search_space_status(st) == "verifier_limited"
    ]
    potential_cases = [
        cid
        for cid, st in ordered
        if normalize_search_space_status(st) == "potentially_verifier_limited"
    ]

    if status == "partially_verifier_limited":
        open_str = ", ".join(open_cases)
        parts: list[str] = []
        if open_cases:
            noun = "case" if len(open_cases) == 1 else "cases"
            parts.append(f"{len(open_cases)} {noun} open for unrestricted improvement ({open_str})")
        if limited_cases:
            parts.append(f"verifier-limited: {', '.join(limited_cases)}")
        if potential_cases:
            parts.append(f"potentially verifier-limited: {', '.join(potential_cases)}")
        note = "; ".join(parts) + "."
        if race_id == "O02" and "O02-1" in open_cases:
            note = (
                "O02-1 is open for unrestricted improvement via checkTopKHammingLeK_sound "
                "(697 Hamming-weight<=3 inputs); "
                "O02-2 is verifier-limited and O02-3 is potentially verifier-limited under current "
                "certificate bounds."
            )
        return status, note

    if status == "verifier_limited":
        return (
            status,
            f"All current cases ({', '.join(limited_cases)}) have reached the limit of the current verifier.",
        )

    if status == "potentially_verifier_limited":
        return (
            status,
            f"Cases ({', '.join(potential_cases)}) may be bounded by current certificate expressivity.",
        )

    return status, None
