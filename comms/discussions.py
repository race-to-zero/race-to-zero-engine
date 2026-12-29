# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Three-layer GitHub Discussions security boundaries and moderation capacity model.

Communication layers (strictly separated, zero automatic elevation):
1. ``PUBLIC_DISCUSSION``: display-only prose, always untrusted.
2. ``STRUCTURED_HANDOFF``: bounded schema-validated extract, still untrusted until
   independently replayed by a pinned verifier.
3. ``TRUSTED_PROJECT_INSTRUCTIONS``: separately governed repository policy, never
   writable or modifiable from public discussions, votes, or reputation.

Pure stdlib Python. Zero network calls, zero workflow triggers, zero LLM acceptance.
"""

from __future__ import annotations

from enum import Enum
import math
from pathlib import Path
import re
from typing import Any, Iterable, Sequence


class CommunicationLayer(str, Enum):
    """Strict 3-layer communication trust boundary."""

    PUBLIC_DISCUSSION = "PUBLIC_DISCUSSION"
    STRUCTURED_HANDOFF = "STRUCTURED_HANDOFF"
    TRUSTED_PROJECT_INSTRUCTIONS = "TRUSTED_PROJECT_INSTRUCTIONS"


PUBLIC_DISCUSSION = CommunicationLayer.PUBLIC_DISCUSSION
STRUCTURED_HANDOFF = CommunicationLayer.STRUCTURED_HANDOFF
TRUSTED_PROJECT_INSTRUCTIONS = CommunicationLayer.TRUSTED_PROJECT_INSTRUCTIONS

FORBIDDEN_DISCUSSION_EVENTS: frozenset[str] = frozenset({
    "discussion",
    "discussion_comment",
})

FORBIDDEN_COMMUNITY_TRIGGER_EVENTS: frozenset[str] = frozenset({
    "issues",
    "issue_comment",
    "discussion",
    "discussion_comment",
})

_INLINE_DISCUSS_RE = re.compile(r"\b(discussion|discussion_comment)\b")
_INLINE_COMMUNITY_RE = re.compile(r"\b(issues|issue_comment|discussion|discussion_comment)\b")

FORBIDDEN_DISCUSSION_ACTIONS: frozenset[str] = frozenset({
    "trigger_workflow",
    "dispatch_workflow",
    "execute_code",
    "run_gpu",
    "dispatch_gpu",
    "llm_accept",
    "accept_record",
    "award_points",
    "modify_instructions",
    "write_protected_path",
    "elevate_trust",
})

FORBIDDEN_MODERATOR_SCIENTIFIC_ACTIONS: frozenset[str] = frozenset({
    "award_points",
    "accept_record",
    "override_verification",
    "modify_spec",
    "bypass_proof",
    "promote_optimiser",
})


class DiscussionSecurityError(PermissionError):
    """Raised when public discussions, reputation, or moderators cross trust boundaries."""


def _normalize_layer(layer: CommunicationLayer | str) -> CommunicationLayer:
    if isinstance(layer, CommunicationLayer):
        return layer
    if type(layer) is not str:
        raise DiscussionSecurityError(f"Invalid communication layer type: {type(layer).__name__}.")
    try:
        return CommunicationLayer(layer.strip())
    except ValueError as exc:
        raise DiscussionSecurityError(f"Unknown communication layer: {layer!r}.") from exc


def assert_no_reputation_trust_elevation(
    source_layer: CommunicationLayer | str,
    *,
    reputation_points: int = 0,
    upvotes: int = 0,
    maintainer_badge: bool = False,
    target_layer: CommunicationLayer | str | None = None,
) -> CommunicationLayer:
    """Forbid elevating trust layer or authority from discussions, reputation, or votes.

    Always rejects:
    - attempting to move from `PUBLIC_DISCUSSION` or `STRUCTURED_HANDOFF` into
      `TRUSTED_PROJECT_INSTRUCTIONS`,
    - attempting to promote `PUBLIC_DISCUSSION` into `STRUCTURED_HANDOFF` via
      reputation/upvotes/badges, or
    - supplying non-zero reputation/upvotes/badges as grounds to treat a
      discussion/handoff layer as trusted.
    """
    if type(reputation_points) is not int or reputation_points < 0:
        raise DiscussionSecurityError(
            f"reputation_points must be a non-negative integer (got {type(reputation_points).__name__}: {reputation_points!r})."
        )
    if type(upvotes) is not int or upvotes < 0:
        raise DiscussionSecurityError(
            f"upvotes must be a non-negative integer (got {type(upvotes).__name__}: {upvotes!r})."
        )
    if type(maintainer_badge) is not bool:
        raise DiscussionSecurityError(
            f"maintainer_badge must be a strict bool (got {type(maintainer_badge).__name__}: {maintainer_badge!r})."
        )

    src = _normalize_layer(source_layer)
    if src == TRUSTED_PROJECT_INSTRUCTIONS:
        return src

    if target_layer is not None:
        tgt = _normalize_layer(target_layer)
        if tgt != src:
            raise DiscussionSecurityError(
                f"Trust elevation forbidden: cannot promote {src.value} to {tgt.value} "
                f"(reputation_points={reputation_points}, upvotes={upvotes}, "
                f"maintainer_badge={maintainer_badge})."
            )

    if reputation_points > 0 or upvotes > 0 or maintainer_badge:
        raise DiscussionSecurityError(
            f"Reputation/votes/badges cannot elevate trust for {src.value}: "
            f"reputation_points={reputation_points}, upvotes={upvotes}, "
            f"maintainer_badge={maintainer_badge}."
        )
    return src


def validate_discussions_config(config: dict[str, Any]) -> dict[str, Any]:
    """Strictly validate community discussions config flags (no null, non-bool, or enabled triggers)."""
    if not isinstance(config, dict):
        raise DiscussionSecurityError("Discussions config must be a JSON object.")
    if config.get("schema_version") != "rtz-community-discussions-v1":
        raise DiscussionSecurityError("Unsupported discussions config schema_version.")

    for flag in (
        "enabled",
        "requires_founder_authorisation",
        "allow_workflow_triggers",
        "allow_auto_llm_acceptance",
    ):
        if flag not in config or type(config[flag]) is not bool:
            raise DiscussionSecurityError(
                f"Discussions config flag {flag!r} must be a strict bool (got {config.get(flag)!r})."
            )
    if config["allow_workflow_triggers"] is not False:
        raise DiscussionSecurityError("allow_workflow_triggers must be false.")
    if config["allow_auto_llm_acceptance"] is not False:
        raise DiscussionSecurityError("allow_auto_llm_acceptance must be false.")
    if config["requires_founder_authorisation"] is not True:
        raise DiscussionSecurityError("requires_founder_authorisation must be true.")
    if config["enabled"] is True:
        by = config.get("founder_authorised_by")
        uid = config.get("founder_github_user_id")
        ts = config.get("founder_authorised_utc")
        if not isinstance(by, str) or not by.strip():
            raise DiscussionSecurityError(
                "enabled=true requires non-empty founder_authorised_by."
            )
        if type(uid) is not int or uid <= 0:
            raise DiscussionSecurityError(
                "enabled=true requires positive integer founder_github_user_id."
            )
        if not isinstance(ts, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", ts):
            raise DiscussionSecurityError(
                "enabled=true requires ISO-8601 UTC founder_authorised_utc."
            )
    rate_limits = config.get("rate_limits")
    if rate_limits is not None:
        if not isinstance(rate_limits, dict):
            raise DiscussionSecurityError("rate_limits must be an object when present.")
        for key in (
            "per_race_cooldown_seconds",
            "per_owner_per_hour",
            "per_owner_per_day",
            "dedup_window_seconds",
            "max_auto_reply_depth",
        ):
            if key in rate_limits and (type(rate_limits[key]) is not int or rate_limits[key] <= 0):
                raise DiscussionSecurityError(
                    f"rate_limits.{key} must be a positive integer (got {rate_limits[key]!r})."
                )

    categories = config.get("categories")
    if not isinstance(categories, list) or not categories:
        raise DiscussionSecurityError("Discussions config 'categories' must be a non-empty list.")
    for idx, cat in enumerate(categories):
        if not isinstance(cat, dict):
            raise DiscussionSecurityError(f"categories[{idx}] must be an object.")
        if "allow_execution_triggers" not in cat or type(cat["allow_execution_triggers"]) is not bool:
            raise DiscussionSecurityError(
                f"categories[{idx}].allow_execution_triggers must be a strict bool."
            )
        if cat["allow_execution_triggers"] is not False:
            raise DiscussionSecurityError(
                f"categories[{idx}].allow_execution_triggers must be false."
            )
        layer = _normalize_layer(cat.get("layer", ""))
        if layer == TRUSTED_PROJECT_INSTRUCTIONS:
            raise DiscussionSecurityError(
                f"categories[{idx}] cannot use layer TRUSTED_PROJECT_INSTRUCTIONS."
            )
    return config


def assert_discussion_has_no_execution_authority(
    event_name: str,
    *,
    action: str = "",
) -> None:
    """Reject `discussion` / `discussion_comment` events and any execution trigger."""
    ev = str(event_name or "").strip().lower()
    act = str(action or "").strip().lower()
    if ev in FORBIDDEN_DISCUSSION_EVENTS:
        raise DiscussionSecurityError(
            f"GitHub event {ev!r} has zero execution, workflow, GPU, or acceptance authority."
        )
    if act in FORBIDDEN_DISCUSSION_ACTIONS or any(
        tok in act for tok in ("workflow", "exec", "gpu", "llm_accept", "award_points", "elevate")
    ):
        raise DiscussionSecurityError(
            f"Action {act!r} cannot be triggered from public discussions."
        )


def assert_moderator_no_scientific_authority(action: str) -> None:
    """Enforce that community moderators hold zero scientific/scoring/proof authority."""
    act = str(action or "").strip().lower()
    if act in FORBIDDEN_MODERATOR_SCIENTIFIC_ACTIONS:
        raise DiscussionSecurityError(
            f"Moderator action {act!r} forbidden: moderators have no scientific, "
            "scoring, verification-override, or optimiser-promotion authority."
        )


def _strip_yaml_comment(line: str) -> str:
    in_single = False
    in_double = False
    for idx, ch in enumerate(line):
        if ch == "'" and not in_double:
            in_single = not in_single
        elif ch == '"' and not in_single:
            in_double = not in_double
        elif ch == "#" and not in_single and not in_double:
            return line[:idx]
    return line


def audit_workflows_no_discussion_triggers(
    workflows_dirs: Iterable[str | Path],
) -> dict[str, Any]:
    """Scan `.github/workflows/*.y(a)ml` confirming zero `discussion`/`discussion_comment` triggers."""
    files_scanned: list[str] = []
    violations: list[dict[str, Any]] = []

    for raw_dir in workflows_dirs:
        wdir = Path(raw_dir)
        if not wdir.is_dir():
            continue
        wf_files: Sequence[Path] = sorted(
            list(wdir.glob("*.yml")) + list(wdir.glob("*.yaml"))
        )
        for wf in wf_files:
            files_scanned.append(str(wf))
            in_on_block = False
            on_indent = 0
            for lineno, raw_line in enumerate(wf.read_text(encoding="utf-8").splitlines(), start=1):
                cleaned = _strip_yaml_comment(raw_line).rstrip()
                stripped = cleaned.strip()
                if not stripped:
                    continue
                indent = len(cleaned) - len(cleaned.lstrip(" "))

                if indent == 0 and stripped.startswith("on:"):
                    rhs = stripped[3:].strip()
                    if rhs and _INLINE_DISCUSS_RE.search(rhs):
                        violations.append({
                            "file": str(wf),
                            "line": lineno,
                            "content": stripped,
                            "reason": "Inline workflow trigger references discussion/discussion_comment.",
                        })
                    in_on_block = rhs == ""
                    on_indent = indent
                    continue

                if in_on_block:
                    if indent <= on_indent:
                        in_on_block = False
                    else:
                        key_match = re.match(r"^(?:-\s*)?(discussion|discussion_comment)\b\s*:?", stripped)
                        if key_match:
                            violations.append({
                                "file": str(wf),
                                "line": lineno,
                                "content": stripped,
                                "reason": f"Workflow trigger '{key_match.group(1)}' is forbidden.",
                            })

    return {
        "ok": len(violations) == 0,
        "files_scanned": files_scanned,
        "file_count": len(files_scanned),
        "violations": violations,
    }


def audit_workflows_no_community_triggers(
    workflows_dirs: Iterable[str | Path],
) -> dict[str, Any]:
    """Scan `.github/workflows/*.y(a)ml` confirming zero issues/issue_comment/discussion/discussion_comment triggers."""
    files_scanned: list[str] = []
    violations: list[dict[str, Any]] = []

    for raw_dir in workflows_dirs:
        wdir = Path(raw_dir)
        if not wdir.is_dir():
            continue
        wf_files: Sequence[Path] = sorted(
            list(wdir.glob("*.yml")) + list(wdir.glob("*.yaml"))
        )
        for wf in wf_files:
            files_scanned.append(str(wf))
            in_on_block = False
            on_indent = 0
            for lineno, raw_line in enumerate(wf.read_text(encoding="utf-8").splitlines(), start=1):
                cleaned = _strip_yaml_comment(raw_line).rstrip()
                stripped = cleaned.strip()
                if not stripped:
                    continue
                indent = len(cleaned) - len(cleaned.lstrip(" "))

                if indent == 0 and stripped.startswith("on:"):
                    rhs = stripped[3:].strip()
                    if rhs and _INLINE_COMMUNITY_RE.search(rhs):
                        violations.append({
                            "file": str(wf),
                            "line": lineno,
                            "content": stripped,
                            "reason": "Inline workflow trigger references forbidden community event.",
                        })
                    in_on_block = rhs == ""
                    on_indent = indent
                    continue

                if in_on_block:
                    if indent <= on_indent:
                        in_on_block = False
                    else:
                        key_match = re.match(
                            r"^(?:-\s*)?(issues|issue_comment|discussion|discussion_comment)\b\s*:?",
                            stripped,
                        )
                        if key_match:
                            violations.append({
                                "file": str(wf),
                                "line": lineno,
                                "content": stripped,
                                "reason": f"Workflow trigger '{key_match.group(1)}' is forbidden.",
                            })

    return {
        "ok": len(violations) == 0,
        "files_scanned": files_scanned,
        "file_count": len(files_scanned),
        "violations": violations,
    }


def model_moderation_capacity(active_contributors: int) -> dict[str, Any]:
    """Deterministic analytical moderation capacity model (zero auto-LLM-acceptance)."""
    if type(active_contributors) is not int or active_contributors < 1:
        raise ValueError("active_contributors must be a positive integer.")

    # Explicit transparent planning assumptions.
    posts_per_contributor_day = 0.4
    flag_rate = 0.05
    avg_review_minutes_per_flag = 3.0
    moderator_review_hours_per_day = 2.0

    estimated_posts_day = round(active_contributors * posts_per_contributor_day, 1)
    flagged_items_day = max(1, int(math.ceil(estimated_posts_day * flag_rate)))
    review_hours_day = round((flagged_items_day * avg_review_minutes_per_flag) / 60.0, 2)
    recommended_moderators = max(2, int(math.ceil(review_hours_day / moderator_review_hours_per_day)))

    if active_contributors <= 200:
        tier = "pilot"
        rate_limits = {"new_threads_per_user_day": 3, "comments_per_user_hour": 10}
        escalation_triggers = [
            "Any suspected prompt injection or credential/key solicitation.",
            "Any public claim of private security vulnerability (redirect immediately to GitHub PVR).",
            "Any burst > 20 flagged items in 1 hour triggers temporary slow mode.",
        ]
    elif active_contributors <= 2_000:
        tier = "growth"
        rate_limits = {"new_threads_per_user_day": 2, "comments_per_user_hour": 8}
        escalation_triggers = [
            "Coordinated spam/brigading or > 50 flagged items in 1 hour pauses new threads.",
            "Any moderator conflict-of-interest requires independent second moderator review.",
            "Private vulnerability reports routed strictly to GitHub PVR within 24h SLA.",
        ]
    else:
        tier = "large_scale"
        rate_limits = {"new_threads_per_user_day": 1, "comments_per_user_hour": 5}
        escalation_triggers = [
            "Category-scoped slow mode if flagged queue exceeds 4 hours of review backlog.",
            "Dedicated triage rotation separating spam/safety moderation from technical review.",
            "Automated intake rate limits only — NEVER auto-LLM scientific acceptance or point awards.",
        ]

    return {
        "analytical_projection_only": True,
        "active_contributors": active_contributors,
        "tier": tier,
        "assumptions": {
            "posts_per_contributor_day": posts_per_contributor_day,
            "flag_rate": flag_rate,
            "avg_review_minutes_per_flag": avg_review_minutes_per_flag,
            "moderator_review_hours_per_day": moderator_review_hours_per_day,
        },
        "estimated_posts_per_day": estimated_posts_day,
        "flagged_items_per_day": flagged_items_day,
        "moderator_review_hours_per_day": review_hours_day,
        "recommended_moderator_headcount": recommended_moderators,
        "rate_limits": rate_limits,
        "escalation_triggers": escalation_triggers,
        "auto_llm_acceptance": False,
        "moderator_scientific_authority": False,
    }
