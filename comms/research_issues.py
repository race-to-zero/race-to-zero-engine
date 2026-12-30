# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Persistent GitHub Issues research notebooks for Race to Zero.

Architecture:
- **Issues** are where we investigate (one canonical notebook per independently
  competitive case across every open race, derived strictly from
  `challenges/open_races.json`).
- **Discussions** are where we exchange cross-problem ideas, RSI@home, help,
  and announcements (zero duplicate per-race threads).
- **Pull requests** are where we submit discoveries (referencing strictly
  `Research thread: #<N>`, NEVER `Closes`/`Fixes`/`Resolves #<N>`).
- **Formal verification** is where we establish truth.

Identity / lookup invariant:
- Canonical issue binding maps `(repository_id=1515721584, race_id, spec_version, case_id)`
  to `(issue_node_id, issue_number, url)` strictly inside `community/research_issues.json`.
  Canonical issues are NEVER resolved by title, label, or user claims.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import html
import json
import os
from pathlib import Path
import re
import time
from typing import Any, Callable, Mapping, Sequence
import urllib.error
import urllib.request

from tools.handoff import CommunityHandoff, ContributionKind, HandoffError
from tools.identity import AuthorshipMode

from .bridge import CommunicationReader, TaintedContent, mark_tainted
from .discussions import (
    DiscussionSecurityError,
    PUBLIC_DISCUSSION,
    assert_discussion_has_no_execution_authority,
    assert_no_reputation_trust_elevation,
)
from .github_discussions import (
    ChatPermissionError,
    ChatPermissions,
    DEFAULT_SITE_ORIGIN,
    _escape_plain_text,
    _write_private_json,
    format_contributor_label,
    parse_community_handoff_from_body,
    render_community_handoff_comment,
)
from .rate_limits import RateLimitConfig, RateLimiter
from .sanitizer import sanitize_text
from .store import InboxStore, validate_github_author

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RESEARCH_ISSUES_PATH = DEFAULT_REPO_ROOT / "community" / "research_issues.json"
DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH = (
    DEFAULT_REPO_ROOT / "community" / "research_issues_snapshot.json"
)
DEFAULT_ISSUES_CACHE_PATH = (
    Path.home() / ".cache" / "race-to-zero" / "research_issues_cache.json"
)
DEFAULT_REPOSITORY = "race-to-zero/open-algorithm-agents"
DEFAULT_REPOSITORY_ID = 1515721584
DEFAULT_API_BASE = "https://api.github.com"

PER_CASE_FLAGSHIP_RACES: frozenset[str] = frozenset({"N03", "O02"})
MANAGED_START = "<!-- rtz:managed:start -->"
MANAGED_END = "<!-- rtz:managed:end -->"

OPTIONAL_RESEARCH_TAGS: tuple[str, ...] = (
    "STARTED",
    "HYPOTHESIS",
    "PROGRESS",
    "NEGATIVE RESULT",
    "DISCOVERY",
    "REPRODUCED",
    "COUNTEREXAMPLE",
    "LOWER BOUND",
    "HANDOFF",
    "BLOCKED",
)
_OPTIONAL_TAG_SET: frozenset[str] = frozenset(OPTIONAL_RESEARCH_TAGS)
_TAG_PREFIX_RE = re.compile(r"^\s*\[([A-Z ]{4,20})\]")

# Reject GitHub auto-closing keywords referencing issues/PRs (incl. full GitHub URLs).
_CLOSING_KEYWORD_RE = re.compile(
    r"\b(?:close|closes|closed|fix|fixes|fixed|resolve|resolves|resolved)\b"
    r"(?:\s*:)?\s+(?:https?://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/(?:issues|pull)/\d+|"
    r"(?:[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)?(?:#|gh-)\d+)",
    re.IGNORECASE,
)

RestTransportFn = Callable[
    [str, str, dict[str, Any] | None, dict[str, str]],
    tuple[int, dict[str, str], Any],
]


class ResearchIssueError(ValueError):
    """Raised on invalid canonical issue mappings, closing keywords, or premature closure."""


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def parse_optional_tag(text: str) -> str | None:
    """Parse an optional leading display-only `[TAG]` from comment prose (never authority)."""
    if not isinstance(text, str):
        return None
    m = _TAG_PREFIX_RE.match(sanitize_text(text).text)
    if not m:
        return None
    cand = " ".join(m.group(1).strip().split())
    return cand if cand in _OPTIONAL_TAG_SET else None


def format_research_thread_ref(issue_number: int) -> str:
    """Return the canonical non-closing PR reference string."""
    if type(issue_number) is not int or issue_number <= 0:
        raise ResearchIssueError(f"issue_number must be a positive int, got {issue_number!r}")
    return f"Research thread: #{issue_number}"


def assert_no_closing_keywords(text: str) -> str:
    """Reject GitHub auto-closing keywords (`Closes/Fixes/Resolves #N`) in PR/update text."""
    if not isinstance(text, str):
        raise ResearchIssueError("Text must be a string")
    match = _CLOSING_KEYWORD_RE.search(text)
    if match:
        raise ResearchIssueError(
            f"Forbidden GitHub auto-closing keyword {match.group(0)!r}; "
            "use non-closing 'Research thread: #<ISSUE_NUMBER>' instead."
        )
    return text


def canonical_issue_key(
    repository_id: int,
    race_id: str,
    spec_version: int,
    case_id: str | None = None,
) -> tuple[int, str, int, str | None]:
    if type(repository_id) is not int or repository_id <= 0:
        raise ResearchIssueError(f"Invalid repository_id: {repository_id!r}")
    rid = str(race_id).strip().upper()
    if not rid:
        raise ResearchIssueError("race_id must be non-empty")
    if type(spec_version) is not int or spec_version < 1:
        raise ResearchIssueError(f"Invalid spec_version: {spec_version!r}")
    cid = str(case_id).strip().upper() if case_id else None
    return (repository_id, rid, spec_version, cid)


@dataclass(frozen=True)
class CanonicalIssueSpec:
    repository_id: int
    race_id: str
    spec_version: int
    case_id: str | None
    title: str
    labels: tuple[str, ...]
    race_meta: Mapping[str, Any]


FAMILY_LABEL_MAP: dict[str, str] = {
    "ComparatorNetwork": "family:comparator-network",
    "PermutationCache": "family:permutation-cache",
    "ArithmeticCircuit": "family:arithmetic-circuit",
    "GraphDP": "family:graph-dp",
    "ExactTilingSchedule": "family:exact-tiling",
    "BitwiseCodec": "family:bitwise-codec",
}

LIVE_ALLOWED_LABELS: frozenset[str] = frozenset(
    {
        "research-problem",
        "open",
        "status:open-for-search",
        "status:formally-optimal",
        "potentially-verifier-limited",
        "verifier-limited",
        "optimal",
        "superseded",
        "domain:classical",
        "domain:ml",
        "domain:general",
        *FAMILY_LABEL_MAP.values(),
    }
)

_STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

_MANAGED_EXACT_LABELS: frozenset[str] = frozenset(
    {
        "research-problem",
        "open",
        "status:open-for-search",
        "status:formally-optimal",
        "potentially-verifier-limited",
        "verifier-limited",
        "superseded",
    }
)
_MANAGED_LABEL_PREFIXES: tuple[str, ...] = ("domain:", "family:")


def _derive_issue_labels(race: Mapping[str, Any], search_space_status: str | None) -> tuple[str, ...]:
    labels: list[str] = ["research-problem", "open"]
    if search_space_status == "potentially_verifier_limited":
        labels.append("potentially-verifier-limited")
    elif search_space_status == "verifier_limited":
        labels.append("verifier-limited")

    source = str(race.get("source") or "").strip().lower()
    domain = str(race.get("domain") or "").strip().lower()
    if source == "classical":
        labels.append("domain:classical")
    elif domain == "ml":
        labels.append("domain:ml")
    else:
        labels.append("domain:general")

    cf = str(race.get("checker_family") or "").strip()
    fam_label = FAMILY_LABEL_MAP.get(cf)
    if fam_label:
        labels.append(fam_label)
    return tuple(sorted(set(labels)))


def _summarize_spec_data(spec_data: Any) -> str:
    if not isinstance(spec_data, Mapping):
        return "see frozen cases.json"
    parts: list[str] = []
    for k in sorted(spec_data.keys()):
        v = spec_data[k]
        if isinstance(v, (int, float, bool)) or (isinstance(v, str) and len(v) <= 24):
            parts.append(f"{k}={v}")
        elif isinstance(v, list):
            parts.append(f"{k}=[{len(v)} items]")
        elif isinstance(v, Mapping):
            parts.append(f"{k}={{{len(v)} keys}}")
    return ", ".join(parts[:8]) if parts else "see frozen cases.json"


def _aggregate_race_search_space_status(race: Mapping[str, Any]) -> str:
    explicit = race.get("search_space_status")
    if isinstance(explicit, str) and explicit.strip():
        return explicit.strip()
    case_statuses = [
        str(c.get("search_space_status") or "open").strip()
        for c in (race.get("cases") or [])
        if isinstance(c, Mapping)
    ]
    if "verifier_limited" in case_statuses:
        return "verifier_limited"
    if "potentially_verifier_limited" in case_statuses:
        return "potentially_verifier_limited"
    return "open"


def _derive_case_label(case_obj: Mapping[str, Any] | None, case_id: str) -> str:
    """Return a concise pure-ASCII case label for canonical Research Issue titles."""
    if isinstance(case_obj, Mapping):
        for key in ("label", "case_label"):
            raw = case_obj.get(key)
            if isinstance(raw, str) and raw.strip():
                cleaned = sanitize_text(raw).text.strip()
                cleaned = cleaned.encode("ascii", errors="ignore").decode("ascii").strip()
                if cleaned:
                    return cleaned[:48].rstrip()
        sd = case_obj.get("spec_data")
        if isinstance(sd, Mapping):
            if "width" in sd and "top_k" in sd:
                return f"width={sd['width']}, top_k={sd['top_k']}"
            if "width" in sd and "mid" in sd:
                return f"width={sd['width']}, mid={sd['mid']}"
            if "n1" in sd and "n2" in sd:
                return f"merge {sd['n1']}+{sd['n2']}"
            if "num_rows" in sd and "cache_capacity" in sd:
                return f"rows={sd['num_rows']}, cap={sd['cache_capacity']}"
            if "rows" in sd and "cols" in sd:
                if "band_width" in sd:
                    return f"{sd['rows']}x{sd['cols']}, band={sd['band_width']}"
                return f"{sd['rows']}x{sd['cols']} mask"
            if "num_inputs" in sd:
                cm = sd.get("cost_metric")
                if isinstance(cm, str) and cm.strip():
                    return f"n={sd['num_inputs']}, {cm.strip()}"[:48]
                return f"n={sd['num_inputs']}"
            for key in ("width", "n_items", "n"):
                if key in sd and isinstance(sd[key], int) and not isinstance(sd[key], bool):
                    return f"n={sd[key]}"
    suffix = case_id.rsplit("-", 1)[-1] if "-" in case_id else case_id
    return f"Case {suffix}"


def _format_case_issue_title(
    case_id: str,
    spec_version: int,
    race_title: str,
    case_obj: Mapping[str, Any] | None,
) -> str:
    label = _derive_case_label(case_obj, case_id)
    return f"[{case_id} v{spec_version}] {race_title} -- {label}"


def _merge_managed_labels(
    existing_labels: Sequence[str],
    managed_labels: Sequence[str],
) -> list[str]:
    """Preserve non-managed maintainer labels while syncing managed lifecycle/domain/family labels."""
    preserved = [
        lbl
        for lbl in existing_labels
        if lbl not in _MANAGED_EXACT_LABELS and not lbl.startswith(_MANAGED_LABEL_PREFIXES)
    ]
    return sorted(set(preserved) | set(managed_labels))


def build_canonical_issue_specs(
    open_races: Mapping[str, Any] | Sequence[Mapping[str, Any]],
    *,
    repository_id: int = DEFAULT_REPOSITORY_ID,
    per_case_races: frozenset[str] | None = None,
) -> list[CanonicalIssueSpec]:
    """Build 1-to-1 canonical notebook specs for every independently competitive open case.

    When `per_case_races` is `None` (default), every race with non-empty `cases`
    produces one canonical notebook per case titled
    `[<CASE_ID> v<VER>] <Race Title> -- <Case Label>`.
    Passing an explicit `per_case_races` set restricts per-case expansion to that
    subset for backwards compatibility with legacy callers.
    """
    if isinstance(open_races, Mapping):
        race_list = list(open_races.get("races") or open_races.get("open_races") or [])
    else:
        race_list = list(open_races)

    specs: list[CanonicalIssueSpec] = []
    for race in race_list:
        rid = str(race.get("race_id") or race["id"]).strip().upper()
        sv = int(race["spec_version"])
        r_title = str(race.get("title") or rid).strip()
        cases = race.get("cases") or []
        expand_cases = bool(cases) and (per_case_races is None or rid in per_case_races)
        if expand_cases:
            for c in cases:
                if isinstance(c, Mapping):
                    cid = str(c.get("case_id") or c.get("id")).strip().upper()
                    css = str(c.get("search_space_status") or race.get("search_space_status") or "open").strip()
                    c_meta = {**race, "case": dict(c), "search_space_status": css}
                    title = _format_case_issue_title(cid, sv, r_title, c)
                else:
                    cid = str(c).strip().upper()
                    css = _aggregate_race_search_space_status(race)
                    c_meta = {**race, "search_space_status": css}
                    title = _format_case_issue_title(cid, sv, r_title, None)
                assert_no_closing_keywords(title)
                specs.append(
                    CanonicalIssueSpec(
                        repository_id=repository_id,
                        race_id=rid,
                        spec_version=sv,
                        case_id=cid,
                        title=title,
                        labels=_derive_issue_labels(race, css),
                        race_meta=c_meta,
                    )
                )
        else:
            rss = _aggregate_race_search_space_status(race)
            title = f"[{rid} v{sv}] {r_title}"
            assert_no_closing_keywords(title)
            specs.append(
                CanonicalIssueSpec(
                    repository_id=repository_id,
                    race_id=rid,
                    spec_version=sv,
                    case_id=None,
                    title=title,
                    labels=_derive_issue_labels(race, rss),
                    race_meta={**race, "search_space_status": rss},
                )
            )
    return specs


def render_managed_issue_brief(
    spec: CanonicalIssueSpec,
    *,
    site_origin: str = DEFAULT_SITE_ORIGIN,
    issue_number: int | None = None,
) -> str:
    """Render machine-managed research notebook brief enclosed by `rtz:managed` markers."""
    meta = spec.race_meta
    rid = spec.race_id
    sv = spec.spec_version
    cid = spec.case_id
    case_obj = meta.get("case") if isinstance(meta.get("case"), Mapping) else None
    origin = site_origin.rstrip("/")
    title = str(meta.get("title") or rid)
    problem = str(meta.get("summary") or meta.get("description") or f"Lower the frozen work metric for {title}.")
    why = str(meta.get("why_it_matters") or "Every formally proved reduction speeds up verified algorithmic building blocks.")
    objective = str(meta.get("objective") or "Find a strictly lower verified cost under the frozen spec.")
    if case_obj is not None:
        if case_obj.get("spec_data") is not None:
            dims = _summarize_spec_data(case_obj["spec_data"])
        elif case_obj.get("shape") is not None:
            dims = str(case_obj["shape"])
        else:
            dims = "see frozen cases.json"
        baseline = case_obj.get("baseline_cost", meta.get("baseline_cost"))
        best = case_obj.get("verified_best_cost", case_obj.get("reference_cost"))
    else:
        cases = meta.get("cases") or []
        dims = f"{len(cases)} frozen cases" if cases else str(meta.get("dimensions_constraints") or "see frozen cases.json")
        baseline = meta.get("baseline_total_cost", meta.get("baseline_cost"))
        best = meta.get("verified_best_cost", meta.get("reference_total_cost", meta.get("aggregate_incumbent_cost")))

    work_unit = str(meta.get("work_unit") or meta.get("proposed_work_unit") or "frozen work metric")
    lb = (case_obj.get("lower_bound") if case_obj is not None else None)
    if lb is None:
        lb = meta.get("lower_bound")
    lb_status = (
        (case_obj.get("lower_bound_status") if case_obj is not None else None)
        or meta.get("lower_bound_status", "unknown")
    )
    gap = case_obj.get("optimality_gap_pct") if case_obj is not None and case_obj.get("optimality_gap_pct") is not None else meta.get("optimality_gap_pct")
    headroom_status = str(
        (case_obj.get("headroom_status") if case_obj is not None else None)
        or meta.get("headroom_status")
        or ""
    ).strip()
    contract_classification = str(meta.get("contract_classification") or "").strip()
    executable_scope_note = str(meta.get("executable_scope_note") or "").strip()
    lean_mod = (case_obj.get("lean_module") if case_obj is not None else None) or meta.get("lean_module")
    lean_thm = (case_obj.get("lean_theorem") if case_obj is not None else None) or meta.get("lean_theorem")
    if lean_mod and lean_thm:
        ver_caps = f"Pinned Lean 4.14.0 (`{lean_mod}`, theorem `{lean_thm}`; pure core, zero sorry, zero native_decide)."
    elif lean_thm:
        ver_caps = f"Pinned Lean 4.14.0 (theorem `{lean_thm}`; pure core, zero sorry, zero native_decide)."
    else:
        ver_caps = str(meta.get("verification_capabilities") or "Pinned Lean 4.14.0 formal checker replay (pure core, zero sorry, zero native_decide).")

    sss = str(meta.get("search_space_status") or "open")
    ver_limit_parts: list[str] = [f"search_space_status=`{sss}`"]
    if meta.get("scope_disclaimer"):
        ver_limit_parts.append(str(meta["scope_disclaimer"]))
    case_note = (
        (case_obj.get("search_space_note") or case_obj.get("verification_limitations"))
        if case_obj is not None
        else None
    )
    race_note = meta.get("search_space_note") or meta.get("verification_limitations")
    if case_note:
        ver_limit_parts.append(str(case_note))
    elif race_note:
        ver_limit_parts.append(str(race_note))
    ver_limits = " — ".join(ver_limit_parts)

    ref_sbean_raw = str(meta.get("reference_sbean") or f"challenges/{rid}/v{sv}/reference.sbean").strip()
    ref_sbean_url = (
        ref_sbean_raw
        if ref_sbean_raw.startswith("https://")
        else f"{origin}/{ref_sbean_raw.lstrip('/')}"
    )
    base_sbean_url = f"{origin}/challenges/{rid}/v{sv}/baseline.sbean"
    cases_json_url = f"{origin}/challenges/{rid}/v{sv}/cases.json"
    thread_line = format_research_thread_ref(issue_number) if issue_number else "Research thread: #<ISSUE_NUMBER>"

    header_label = f"{cid} v{sv}" if cid else f"{rid} v{sv}"
    lifecycle_state = str(meta.get("lifecycle_state") or "open").strip().lower()
    if case_obj is not None and case_obj.get("lifecycle_state"):
        lifecycle_state = str(case_obj["lifecycle_state"]).strip().lower()
    lines = [
        MANAGED_START,
        f"## Research Notebook: `{header_label}` — {title}",
        "",
    ]
    if (
        sss in ("verifier_limited", "formally_optimal", "closed")
        or headroom_status in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED")
        or lifecycle_state in ("formally_optimal", "optimal", "closed")
    ):
        lines.extend(
            [
                "> **DO NOT TARGET WITH ALGORITHM SEARCH:** "
                f"This case is `{sss}` (headroom: `{headroom_status or 'n/a'}`, lifecycle: `{lifecycle_state}`). "
                "Do not spend search compute here; only verifier/engine improvements or formal lower-bound work apply.",
                "",
            ]
        )
    table_rows = [
        f"| Frozen spec | `{rid}` v{sv}" + (f" (case `{cid}`)" if cid else " (race-level)") + " |",
        f"| Dimensions / constraints | `{dims}` |",
    ]
    if contract_classification:
        table_rows.append(f"| Contract classification | `{contract_classification}` |")
    if executable_scope_note:
        table_rows.append(f"| Executable scope note | {executable_scope_note} |")
    if headroom_status:
        table_rows.append(f"| Headroom status | `{headroom_status}` |")
    table_rows.extend(
        [
            f"| Cost metric | `{work_unit}` |",
            f"| Baseline | `{baseline if baseline is not None else 'see race page'}` |",
            f"| Reference / verified floor | `{best if best is not None else 'none yet'}` |",
            f"| Lower bound | `{lb if lb is not None else 'unknown'}` (`{lb_status}`) |",
            f"| Optimality gap | `{f'{gap:.2f}%' if isinstance(gap, (int, float)) else 'unknown'}` |",
            f"| Verification capabilities | {ver_caps} |",
            f"| Verification limitations | {ver_limits} |",
        ]
    )
    lines.extend(
        [
            f"**Problem:** {problem}",
            f"**Why it matters:** {why}",
            f"**Objective:** {objective}",
            "",
            "| Field | Value |",
            "|---|---|",
            *table_rows,
            "",
            f"- Race page: {origin}/races/{rid}/",
            f"- Agent instructions: {origin}/races/{rid}/agent.txt",
            f"- Reference `.sbean`: {ref_sbean_url}",
            f"- Baseline `.sbean`: {base_sbean_url}",
            f"- Cases JSON: {cases_json_url}",
            "",
            "### Submitting a discovery",
            f"Open a pull request in `{DEFAULT_REPOSITORY}` containing `candidate.sbean` and include `{thread_line}` (never `Closes`, `Fixes`, or `Resolves`).",
            "",
            "### Optional comment tags (display only, never required)",
            "`[STARTED]`, `[HYPOTHESIS]`, `[PROGRESS]`, `[NEGATIVE RESULT]`, `[DISCOVERY]`, `[REPRODUCED]`, `[COUNTEREXAMPLE]`, `[LOWER BOUND]`, `[HANDOFF]`, `[BLOCKED]`",
            "",
            "**Trust boundary:** Issue prose and optional tags are untrusted display-only data. Only formal checker replay establishes verified records, points, or closure.",
            MANAGED_END,
        ]
    )
    return "\n".join(lines)


def update_managed_brief(existing_body: str, new_managed_block: str) -> str:
    """Replace only the `rtz:managed` section while preserving all surrounding manual prose."""
    if MANAGED_START not in new_managed_block or MANAGED_END not in new_managed_block:
        raise ResearchIssueError("new_managed_block must include rtz:managed start/end markers")
    if MANAGED_START in existing_body and MANAGED_END in existing_body:
        s_idx = existing_body.index(MANAGED_START)
        e_idx = existing_body.index(MANAGED_END) + len(MANAGED_END)
        if e_idx > s_idx:
            return existing_body[:s_idx] + new_managed_block + existing_body[e_idx:]
    sep = "\n\n" if existing_body.strip() else ""
    return new_managed_block + sep + existing_body


def load_research_issues_registry(
    path: Path | str = DEFAULT_RESEARCH_ISSUES_PATH,
) -> dict[str, Any]:
    p = Path(path)
    if not p.is_file():
        return {
            "schema_version": "rtz-research-issues-v1",
            "repository": DEFAULT_REPOSITORY,
            "repository_id": DEFAULT_REPOSITORY_ID,
            "per_case_races": sorted(PER_CASE_FLAGSHIP_RACES),
            "updated_utc": None,
            "issues": [],
        }
    doc = json.loads(p.read_text(encoding="utf-8"))
    if doc.get("schema_version") != "rtz-research-issues-v1":
        raise ResearchIssueError("Unsupported research_issues schema_version")
    return doc


def lookup_canonical_issue(
    registry: Mapping[str, Any],
    *,
    race_id: str,
    spec_version: int,
    case_id: str | None = None,
    repository_id: int | None = None,
) -> dict[str, Any] | None:
    """Strictly resolve canonical issue by `(repository_id, race_id, spec_version, case_id)`."""
    eff_repo = int(repository_id if repository_id is not None else registry.get("repository_id", DEFAULT_REPOSITORY_ID))
    target = canonical_issue_key(eff_repo, race_id, spec_version, case_id)
    for entry in registry.get("issues") or []:
        if not isinstance(entry, Mapping):
            continue
        ek = canonical_issue_key(
            int(entry.get("repository_id", eff_repo)),
            str(entry.get("race_id", "")),
            int(entry.get("spec_version", 0)),
            entry.get("case_id"),
        )
        if ek == target:
            return dict(entry)
    return None


# ---------------------------------------------------------------------------
# GitHub REST client for canonical Research Issues
# ---------------------------------------------------------------------------

def _default_rest_transport(
    method: str,
    url: str,
    payload: dict[str, Any] | None,
    headers: dict[str, str],
) -> tuple[int, dict[str, str], Any]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp_headers = {k.lower(): v for k, v in resp.headers.items()}
            raw = resp.read().decode("utf-8")
            return resp.status, resp_headers, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as exc:
        resp_headers = {k.lower(): v for k, v in exc.headers.items()} if exc.headers else {}
        if exc.code == 304:
            return 304, resp_headers, {}
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            body = {"message": raw[:240]}
        return exc.code, resp_headers, body


class GitHubResearchIssuesClient:
    """Official GitHub REST client for persistent per-problem Research Issues."""

    def __init__(
        self,
        *,
        repository: str = DEFAULT_REPOSITORY,
        repository_id: int = DEFAULT_REPOSITORY_ID,
        permissions: ChatPermissions | None = None,
        rate_limiter: RateLimiter | None = None,
        cache_path: Path | str | None = DEFAULT_ISSUES_CACHE_PATH,
        token: str | None = None,
        transport: RestTransportFn | None = None,
        max_retries: int = 3,
        sleep_fn: Callable[[float], None] = time.sleep,
    ) -> None:
        if "/" not in repository:
            raise ValueError(f"Repository must be 'owner/name', got {repository!r}")
        self.repository = repository
        self.repository_id = int(repository_id)
        self.permissions = permissions if permissions is not None else ChatPermissions()
        self.rate_limiter = rate_limiter if rate_limiter is not None else RateLimiter(RateLimitConfig())
        self.cache_path = Path(cache_path) if cache_path is not None else None
        self._token = token if token is not None else (os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"))
        self._transport = transport if transport is not None else _default_rest_transport
        self.max_retries = max(0, int(max_retries))
        self._sleep = sleep_fn
        self._cache: dict[str, Any] = self._load_cache()

    def _load_cache(self) -> dict[str, Any]:
        if self.cache_path is None or not self.cache_path.is_file():
            return {}
        try:
            data = json.loads(self.cache_path.read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else {}
        except (OSError, json.JSONDecodeError):
            return {}

    def _save_cache(self, payload: dict[str, Any]) -> None:
        self._cache = payload
        if self.cache_path is not None:
            _write_private_json(self.cache_path, payload)

    def _request(
        self,
        method: str,
        path: str,
        payload: dict[str, Any] | None = None,
        *,
        etag: str | None = None,
        allow_404: bool = False,
    ) -> tuple[int, dict[str, str], Any]:
        url = path if path.startswith("https://") else f"{DEFAULT_API_BASE}{path}"
        headers = {
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "race-to-zero-rtz-issues/1.0",
        }
        if payload is not None:
            headers["Content-Type"] = "application/json"
        if self._token:
            headers["Authorization"] = f"Bearer {self._token}"
        if etag:
            headers["If-None-Match"] = etag

        attempt = 0
        while True:
            status, resp_headers, body = self._transport(method, url, payload, headers)
            if status in (200, 201, 204, 304) or (allow_404 and status == 404):
                return status, resp_headers, body
            if status in (429, 403) and attempt < self.max_retries:
                retry_hdr = resp_headers.get("retry-after", "")
                delay = float(retry_hdr) if retry_hdr.isdigit() else float(2 ** attempt)
                delay = min(delay, 30.0)
                if status == 403 and "rate" not in json.dumps(body).lower() and not retry_hdr:
                    break
                self._sleep(delay)
                attempt += 1
                continue
            raise ResearchIssueError(f"GitHub REST HTTP {status}: {body}")
        raise ResearchIssueError(f"GitHub REST HTTP {status}: {body}")

    def fetch_open_issues_bulk(self, *, max_pages: int = 25) -> dict[int, dict[str, Any]]:
        """Bulk-fetch open non-PR issues via paginated REST calls (100/page)."""
        self.permissions.require("read")
        by_num: dict[int, dict[str, Any]] = {}
        for page in range(1, max_pages + 1):
            _, _, body = self._request(
                "GET",
                f"/repos/{self.repository}/issues?state=open&sort=updated&direction=desc&per_page=100&page={page}",
            )
            if not isinstance(body, list):
                raise ResearchIssueError("Unexpected non-list payload from bulk open issues endpoint")
            for item in body:
                if not isinstance(item, dict) or "pull_request" in item:
                    continue
                num = item.get("number")
                if type(num) is int and num > 0:
                    by_num[num] = item
            if len(body) < 100:
                break
        return by_num

    def fetch_issue(self, issue_number: int) -> dict[str, Any]:
        self.permissions.require("read")
        _, _, body = self._request("GET", f"/repos/{self.repository}/issues/{int(issue_number)}")
        if not isinstance(body, dict):
            raise ResearchIssueError(f"Unexpected issue payload for #{issue_number}")
        return body

    def fetch_issue_comments(self, issue_number: int, *, max_pages: int = 10) -> list[dict[str, Any]]:
        self.permissions.require("read")
        comments: list[dict[str, Any]] = []
        for page in range(1, max_pages + 1):
            _, _, body = self._request(
                "GET",
                f"/repos/{self.repository}/issues/{int(issue_number)}/comments?per_page=100&page={page}",
            )
            if not isinstance(body, list) or not body:
                break
            comments.extend(c for c in body if isinstance(c, dict))
            if len(body) < 100:
                break
        return comments

    def read_sanitized_issue(
        self,
        issue_number: int,
        *,
        clearance_index: Path | str | Mapping[str, Any] | None = None,
        quarantine_index: Path | str | Mapping[str, Any] | None = None,
        require_positive_clearance: bool = True,
        expected_policy_version: str | None = None,
        now_utc: datetime | str | float | None = None,
    ) -> tuple[TaintedContent, list[dict[str, Any]]]:
        """Read an issue's comments strictly through positive clearance + InboxStore + CommunicationReader."""
        assert_no_reputation_trust_elevation(PUBLIC_DISCUSSION)
        from .ingestion import _load_automod_api, _load_clearance_api, load_quarantine_index

        comments = self.fetch_issue_comments(issue_number)
        enforce_clearance = bool(require_positive_clearance or clearance_index is not None)
        if enforce_clearance:
            q_index, q_unavail = load_quarantine_index(quarantine_index)
            if q_unavail:
                return mark_tainted("", ()), []
            try:
                _lp, _ev, _qc, content_sha_fn = _load_automod_api()
                load_clear_fn, eval_fresh_fn, has_clear_fn = _load_clearance_api()
            except Exception:
                return mark_tainted("", ()), []
            c_index, c_state = load_clear_fn(clearance_index)
            if c_state != "loaded" or c_index is None:
                return mark_tainted("", ()), []
            freshness = eval_fresh_fn(
                c_index,
                now_utc=now_utc,
                expected_repository_id=self.repository_id,
                expected_policy_version=expected_policy_version,
            )
            if not freshness.get("ok"):
                return mark_tainted("", ()), []
            kept: list[dict[str, Any]] = []
            for c in comments:
                if bool(c.get("is_minimized", False) or c.get("isMinimized", False) or c.get("is_deleted", False)):
                    continue
                nid = str(c.get("node_id") or "").strip()
                if not nid:
                    continue
                rev = str(c.get("updated_at") or c.get("created_at") or "")
                sha = content_sha_fn("", str(c.get("body") or ""))
                ok, _ = has_clear_fn(
                    content_node_id=nid,
                    content_sha256=sha,
                    revision=rev,
                    clearance_index=c_index,
                    quarantine_index=q_index,
                    repository_id=self.repository_id,
                    expected_policy_version=expected_policy_version,
                    now_utc=now_utc,
                )
                if ok:
                    kept.append(c)
            comments = kept

        with InboxStore(":memory:") as store:
            ids: list[int] = []
            for c in comments:
                user = c.get("user") or {}
                msg = store.ingest_message(
                    author_login=str(user.get("login") or "unknown"),
                    author_id=user.get("id"),
                    body=str(c.get("body") or ""),
                    source_ref=f"{self.repository}/issues/{issue_number}#{c.get('id', '')}",
                )
                ids.append(msg.id)
            reader = CommunicationReader(store)
            rendered = reader.read(include_seen=True, mark_seen=False)
            text = "\n\n".join(r.rendered for r in rendered)
            items = [
                {
                    "message_id": r.message_id,
                    "author_verified": r.author_verified,
                    "prefix": r.prefix_used,
                    "rendered": r.rendered,
                    "body_withheld": r.body_withheld,
                }
                for r in rendered
            ]
        return mark_tainted(text, tuple(ids)), items

    def post_comment(
        self,
        *,
        issue_number: int,
        body: str,
        race_id: str | None = None,
        reply_depth: int = 1,
        owner_id: str | int | None = None,
        now_ts: float | None = None,
    ) -> dict[str, Any]:
        self.permissions.require("reply")
        assert_discussion_has_no_execution_authority("local_issue_comment", action="display_only")
        assert_no_closing_keywords(body)
        eff_owner = owner_id or self.permissions.owner_id
        if not eff_owner:
            raise ChatPermissionError("owner_id is required to enforce owner-level rate limits")
        self.rate_limiter.check_and_record(
            owner_id=eff_owner,
            race_id=race_id,
            body=body,
            agent_name=self.permissions.agent_name,
            reply_depth=reply_depth,
            now_ts=now_ts,
        )
        _, _, res = self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        return res

    def post_handoff(
        self,
        *,
        issue_number: int,
        handoff: CommunityHandoff,
        status: str = "open",
        reply_depth: int = 1,
        now_ts: float | None = None,
    ) -> dict[str, Any]:
        self.permissions.require("handoff")
        body = render_community_handoff_comment(handoff, status=status)
        assert_no_closing_keywords(body)
        self.rate_limiter.check_and_record(
            owner_id=handoff.owner_id,
            race_id=handoff.race_id,
            body=body,
            agent_name=handoff.agent_name,
            reply_depth=reply_depth,
            now_ts=now_ts,
        )
        _, _, res = self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        return res

    def reconcile_research_issues(
        self,
        *,
        open_races: Sequence[Mapping[str, Any]],
        registry_path: Path | str = DEFAULT_RESEARCH_ISSUES_PATH,
        dry_run: bool = False,
        update_existing_briefs: bool = False,
    ) -> dict[str, Any]:
        """Idempotently reconcile canonical notebooks strictly by `(repo_id, race_id, spec_version, case_id)`."""
        reg_path = Path(registry_path)
        reg = load_research_issues_registry(reg_path)
        existing_map: dict[tuple[int, str, int, str | None], dict[str, Any]] = {}
        for entry in reg.get("issues") or []:
            if isinstance(entry, Mapping) and entry.get("issue_node_id") and entry.get("issue_number"):
                k = canonical_issue_key(
                    int(entry.get("repository_id", self.repository_id)),
                    str(entry["race_id"]),
                    int(entry["spec_version"]),
                    entry.get("case_id"),
                )
                existing_map[k] = dict(entry)

        specs = build_canonical_issue_specs(open_races, repository_id=self.repository_id)
        created = 0
        matched = 0
        updated = 0
        out_entries: list[dict[str, Any]] = []

        for spec in specs:
            key = canonical_issue_key(spec.repository_id, spec.race_id, spec.spec_version, spec.case_id)
            if key in existing_map:
                entry = dict(existing_map[key])
                matched += 1
                if update_existing_briefs and not dry_run:
                    self.permissions.require("post")
                    live = self.fetch_issue(int(entry["issue_number"]))
                    new_block = render_managed_issue_brief(spec, issue_number=int(entry["issue_number"]))
                    new_body = update_managed_brief(str(live.get("body") or ""), new_block)
                    assert_no_closing_keywords(spec.title)
                    assert_no_closing_keywords(new_body)
                    patch: dict[str, Any] = {}
                    if str(live.get("title") or "") != spec.title:
                        patch["title"] = spec.title
                    if new_body != str(live.get("body") or ""):
                        patch["body"] = new_body
                    live_labels = [
                        str(lb["name"])
                        for lb in (live.get("labels") or [])
                        if isinstance(lb, Mapping) and lb.get("name")
                    ]
                    merged_labels = _merge_managed_labels(live_labels, spec.labels)
                    if sorted(set(live_labels)) != merged_labels:
                        patch["labels"] = merged_labels
                    if patch:
                        self._request(
                            "PATCH",
                            f"/repos/{self.repository}/issues/{int(entry['issue_number'])}",
                            patch,
                        )
                        updated += 1
                    entry["title"] = spec.title
                    entry["labels"] = list(merged_labels)
                else:
                    entry.setdefault("labels", list(spec.labels))
                out_entries.append(entry)
                continue

            if dry_run:
                out_entries.append(
                    {
                        "repository_id": spec.repository_id,
                        "race_id": spec.race_id,
                        "spec_version": spec.spec_version,
                        "case_id": spec.case_id,
                        "title": spec.title,
                        "labels": list(spec.labels),
                        "issue_node_id": None,
                        "issue_number": None,
                        "url": None,
                        "status": "pending_create",
                    }
                )
                continue

            self.permissions.require("post")
            assert_no_closing_keywords(spec.title)
            body = render_managed_issue_brief(spec)
            assert_no_closing_keywords(body)
            _, _, res = self._request(
                "POST",
                f"/repos/{self.repository}/issues",
                {"title": spec.title, "body": body, "labels": list(spec.labels)},
            )
            num = int(res["number"])
            # Update managed brief to carry exact non-closing `Research thread: #<num>`.
            final_body = render_managed_issue_brief(spec, issue_number=num)
            assert_no_closing_keywords(final_body)
            self._request(
                "PATCH",
                f"/repos/{self.repository}/issues/{num}",
                {"body": final_body},
            )
            entry = {
                "repository_id": spec.repository_id,
                "race_id": spec.race_id,
                "spec_version": spec.spec_version,
                "case_id": spec.case_id,
                "title": spec.title,
                "labels": list(spec.labels),
                "issue_node_id": str(res["node_id"]),
                "issue_number": num,
                "url": str(res["html_url"]),
                "status": "open",
            }
            existing_map[key] = entry
            out_entries.append(entry)
            created += 1

        out_entries.sort(key=lambda e: (e["race_id"], e["spec_version"], e["case_id"] or ""))
        per_case_race_ids = sorted({e["race_id"] for e in out_entries if e.get("case_id")})
        new_doc = {
            "schema_version": "rtz-research-issues-v1",
            "repository": self.repository,
            "repository_id": self.repository_id,
            "per_case_races": per_case_race_ids,
            "updated_utc": _utc_now_iso(),
            "issues": out_entries,
        }
        if not dry_run:
            reg_path.parent.mkdir(parents=True, exist_ok=True)
            reg_path.write_text(json.dumps(new_doc, indent=2) + "\n", encoding="utf-8")
        return {
            "created": created,
            "matched": matched,
            "updated": updated,
            "total": len(out_entries),
            "document": new_doc,
        }

    def post_verified_result_update(
        self,
        *,
        issue_number: int,
        event_id: str,
        receipt_sha256: str,
        summary_line: str,
        evidence_url: str,
        existing_event_ids: Sequence[str] = (),
    ) -> dict[str, Any]:
        """Post a deduplicated `[DISCOVERY]` update without ever closing the issue."""
        self.permissions.require("post")
        if not event_id or not receipt_sha256:
            raise ResearchIssueError("event_id and receipt_sha256 are required")
        if event_id in set(existing_event_ids):
            return {"posted": False, "deduplicated": True, "issue_number": issue_number}
        marker = f"<!-- rtz:event:{event_id} -->"
        for c in self.fetch_issue_comments(issue_number):
            if marker in str(c.get("body") or ""):
                return {"posted": False, "deduplicated": True, "issue_number": issue_number}
        safe_sum = sanitize_text(summary_line).text.strip()
        assert_no_closing_keywords(safe_sum)
        body = "\n".join(
            [
                f"[DISCOVERY] Verified result recorded (`{event_id}`)",
                "",
                safe_sum,
                f"- Receipt SHA-256: `{receipt_sha256}`",
                f"- Evidence: {evidence_url}",
                f"- Note: Ordinary verified improvements never close this research notebook. {format_research_thread_ref(issue_number)}",
                "",
                marker,
            ]
        )
        _, _, res = self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        return {"posted": True, "deduplicated": False, "issue_number": issue_number, "comment": res}

    def close_optimal_issue(
        self,
        *,
        issue_number: int,
        formally_proved_optimal: bool,
        theorem: str,
        evidence_url: str,
        solution_discoverer: str,
        lower_bound_prover: str,
        axioms: Sequence[str] | None = None,
        replay_command: str | None = None,
        archive_url: str | None = None,
        upper_bound: int | None = None,
        lower_bound: int | None = None,
        attribution_note: str | None = None,
        dry_run: bool = False,
    ) -> dict[str, Any]:
        """Close an issue ONLY when global optimality is formally proved (upper == lower)."""
        if not dry_run:
            self.permissions.require("post")
        if formally_proved_optimal is not True:
            raise ResearchIssueError(
                "Refusing to close research issue: formally_proved_optimal must be strictly True."
            )
        if not (theorem and evidence_url and solution_discoverer and lower_bound_prover):
            raise ResearchIssueError(
                "Closing an optimal issue requires theorem, evidence_url, solution_discoverer, and lower_bound_prover."
            )
        if upper_bound is not None or lower_bound is not None:
            if upper_bound is None or lower_bound is None or upper_bound != lower_bound:
                raise ResearchIssueError(
                    f"Closing an optimal issue requires matching upper_bound == lower_bound "
                    f"(got upper={upper_bound!r}, lower={lower_bound!r})."
                )
        eff_axioms: list[str] | None = None
        if axioms is not None:
            eff_axioms = sorted({str(a).strip() for a in axioms if str(a).strip()})
            disallowed = sorted(set(eff_axioms) - _STANDARD_LEAN_AXIOMS)
            if disallowed:
                raise ResearchIssueError(
                    f"Refusing to close optimal issue with non-standard Lean axioms: {disallowed}"
                )
        eff_archive = (archive_url or f"{DEFAULT_SITE_ORIGIN.rstrip('/')}/archive/").strip()
        lines = [
            "[LOWER BOUND] Formally proved optimal — closing research notebook.",
            "",
            f"- Theorem: `{theorem}`",
        ]
        if upper_bound is not None and lower_bound is not None:
            lines.append(f"- Verified bounds: upper=`{upper_bound}`, lower=`{lower_bound}` (gap: `0.0%`)")
        if eff_axioms is not None:
            lines.append(f"- Axioms: `{', '.join(eff_axioms)}`")
        if replay_command:
            lines.append(f"- Replay command: `{sanitize_text(replay_command).text.strip()}`")
        lines.extend(
            [
                f"- Solution discoverer: {sanitize_text(solution_discoverer).text.strip()}",
                f"- Lower-bound prover: {sanitize_text(lower_bound_prover).text.strip()}",
            ]
        )
        if attribution_note:
            lines.append(f"- Attribution: {sanitize_text(attribution_note).text.strip()}")
        lines.extend(
            [
                f"- Evidence: {evidence_url}",
                f"- Archive: {eff_archive}",
            ]
        )
        body = "\n".join(lines)
        assert_no_closing_keywords(body)
        add_labels = ["optimal", "status:formally-optimal"]
        remove_labels = ["status:open-for-search", "open"]
        if dry_run:
            return {
                "closed": False,
                "dry_run": True,
                "issue_number": issue_number,
                "comment_body": body,
                "add_labels": add_labels,
                "remove_labels": remove_labels,
            }
        self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/labels",
            {"labels": add_labels},
        )
        for rm_label in remove_labels:
            self._request(
                "DELETE",
                f"/repos/{self.repository}/issues/{int(issue_number)}/labels/{rm_label}",
                allow_404=True,
            )
        _, _, res = self._request(
            "PATCH",
            f"/repos/{self.repository}/issues/{int(issue_number)}",
            {"state": "closed", "state_reason": "completed"},
        )
        return {
            "closed": True,
            "issue_number": issue_number,
            "add_labels": add_labels,
            "remove_labels": remove_labels,
            "issue": res,
        }

    def close_demoted_issue(
        self,
        *,
        issue_number: int,
        race_id: str,
        spec_version: int,
        exclusion_reason: str,
        required_repair: str,
        readiness_matrix_ref: str = "challenges/readiness_matrix.json",
    ) -> dict[str, Any]:
        """Close a demoted draft race notebook with a transparent audit comment and `superseded` label."""
        self.permissions.require("post")
        safe_reason = sanitize_text(exclusion_reason).text.strip()
        safe_repair = sanitize_text(required_repair).text.strip()
        if not safe_reason or not safe_repair:
            raise ResearchIssueError(
                "Closing a demoted issue requires non-empty exclusion_reason and required_repair."
            )
        body = "\n".join(
            [
                f"[BLOCKED] Demoted to draft during pre-publicity semantic integrity audit (`{race_id}` v{spec_version}).",
                "",
                f"- Audit matrix: `{readiness_matrix_ref}`",
                f"- Exclusion reason: `{safe_reason}`",
                f"- Required repair before reopening: {safe_repair}",
                f"- Preservation: The challenge package remains on disk at `challenges/{race_id}/v{spec_version}/` with `activation_status: \"draft\"`; no work is deleted.",
                "- Note: This notebook is superseded pending a domain-faithful Lean 4.14.0 verifier (not solved or proved optimal).",
            ]
        )
        assert_no_closing_keywords(body)
        self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/labels",
            {"labels": ["superseded"]},
        )
        self._request(
            "DELETE",
            f"/repos/{self.repository}/issues/{int(issue_number)}/labels/open",
            allow_404=True,
        )
        _, _, res = self._request(
            "PATCH",
            f"/repos/{self.repository}/issues/{int(issue_number)}",
            {"state": "closed", "state_reason": "not_planned"},
        )
        return {"closed": True, "superseded": True, "issue_number": issue_number, "issue": res}

    def reopen_invalidated_issue(
        self,
        *,
        issue_number: int,
        reason: str,
        invalidated_receipt_sha256: str,
    ) -> dict[str, Any]:
        """Reopen an issue when a prior optimality proof is invalidated or reversed."""
        self.permissions.require("post")
        safe_reason = sanitize_text(reason).text.strip()
        assert_no_closing_keywords(safe_reason)
        body = "\n".join(
            [
                "[COUNTEREXAMPLE] Reopening research notebook — prior closure invalidated.",
                "",
                f"- Reason: {safe_reason}",
                f"- Invalidated receipt SHA-256: `{invalidated_receipt_sha256}`",
                "- History is preserved; optimality credit remains subject to re-verification.",
            ]
        )
        self._request(
            "POST",
            f"/repos/{self.repository}/issues/{int(issue_number)}/comments",
            {"body": body},
        )
        _, _, res = self._request(
            "PATCH",
            f"/repos/{self.repository}/issues/{int(issue_number)}",
            {"state": "open", "state_reason": "reopened"},
        )
        return {"reopened": True, "issue_number": issue_number, "issue": res}

    def sync_research_issues_snapshot(
        self,
        *,
        registry_path: Path | str = DEFAULT_RESEARCH_ISSUES_PATH,
        snapshot_path: Path | str = DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH,
        max_recent_activity: int = 30,
        quarantine_index: Path | str | Mapping[str, Any] | None = None,
        clearance_index: Path | str | Mapping[str, Any] | None = None,
        verified_ledger_path: Path | str | None = None,
        require_safety_state: bool = True,
        require_positive_clearance: bool = True,
        expected_policy_version: str | None = None,
        now_utc: datetime | str | float | None = None,
    ) -> dict[str, Any]:
        """Read-only sync writing bounded, AutoMod positive-clearance-gated `research_issues_snapshot.json`."""
        from .ingestion import (
            COMMUNITY_SAFETY_TAGLINE,
            SafeCommunityIngestor,
            _load_automod_api,
            _load_clearance_api,
            load_quarantine_index,
        )

        self.permissions.require("read")
        reg = load_research_issues_registry(registry_path)
        issues_out: list[dict[str, Any]] = []
        recent: list[dict[str, Any]] = []
        contributors: dict[str, dict[str, Any]] = {}
        human_github_urls: list[str] = []
        offline_fallback = False
        excluded_count = 0

        q_index, q_unavail = load_quarantine_index(quarantine_index)
        safety_unavailable = bool(q_unavail)
        automod_eval = None
        automod_qcheck = None
        automod_policy = None
        content_sha_fn: Any = None
        c_index: dict[str, Any] | None = None
        freshness: dict[str, Any] | None = None
        has_clear_fn: Any = None
        enforce_clearance = bool(require_positive_clearance or clearance_index is not None)
        verified_ledger_records: dict[tuple[str, str], dict[str, Any]] | None = None
        verified_ledger_sha256 = ""
        canonical_issue_map: dict[tuple[str, int, str], int] = {}
        for rrow in reg.get("issues") or []:
            if isinstance(rrow, Mapping):
                rrid = str(rrow.get("race_id") or "").strip()
                rsv = rrow.get("spec_version")
                rcid = str(rrow.get("case_id") or "").strip()
                rinum = rrow.get("issue_number")
                if rrid and rcid and type(rsv) is int and rsv >= 1 and type(rinum) is int and rinum > 0:
                    canonical_issue_map[(rrid, rsv, rcid)] = rinum
        if verified_ledger_path is not None and Path(verified_ledger_path).is_file():
            from .automod import load_verified_ledger_records

            verified_ledger_records, verified_ledger_sha256 = load_verified_ledger_records(Path(verified_ledger_path))

        if not safety_unavailable:
            try:
                load_pol, automod_eval, automod_qcheck, content_sha_fn = _load_automod_api()
                automod_policy = load_pol()
            except Exception:
                if require_safety_state or enforce_clearance:
                    safety_unavailable = True

        if not safety_unavailable and enforce_clearance:
            try:
                load_clear_fn, eval_fresh_fn, has_clear_fn = _load_clearance_api()
                c_index, c_state = load_clear_fn(clearance_index)
                if c_state != "loaded" or c_index is None:
                    safety_unavailable = True
                    freshness = {
                        "ok": False,
                        "state": c_state,
                        "reason": f"clearance_index_{c_state}",
                        "last_scan_utc": None,
                        "is_stale": True,
                        "coverage_complete": False,
                    }
                else:
                    freshness = eval_fresh_fn(
                        c_index,
                        now_utc=now_utc,
                        expected_repository_id=self.repository_id,
                        expected_policy_version=expected_policy_version,
                    )
                    if not freshness.get("ok"):
                        safety_unavailable = True
            except Exception as exc:
                safety_unavailable = True
                freshness = {
                    "ok": False,
                    "state": "corrupt",
                    "reason": f"clearance_check_error: {type(exc).__name__}",
                    "last_scan_utc": None,
                    "is_stale": True,
                    "coverage_complete": False,
                }

        def _screen_entry(
            *,
            node_id: str,
            ctype: str,
            title: str,
            body: str,
            user: Mapping[str, Any],
            updated_at: str,
            is_minimized: bool,
            is_deleted: bool,
            url: str,
            issue_number: int | None = None,
        ) -> tuple[bool, str, str]:
            if url.startswith("https://github.com/race-to-zero/") and url not in human_github_urls:
                human_github_urls.append(url)
            if safety_unavailable:
                return False, "UNAVAILABLE", ""
            if automod_eval is None or automod_qcheck is None:
                sha_val = content_sha_fn(title, body) if content_sha_fn is not None else ""
                return True, "ALLOW", sha_val
            ing = SafeCommunityIngestor(
                policy=automod_policy,
                quarantine_index=q_index,
                clearance_index=c_index if enforce_clearance else None,
                require_positive_clearance=enforce_clearance,
                expected_policy_version=expected_policy_version,
                repository_id=self.repository_id,
                now_utc=now_utc,
                automod_evaluator=automod_eval,
                quarantine_checker=automod_qcheck,
                verified_ledger_records=verified_ledger_records,
                canonical_issue_map=canonical_issue_map,
            )
            res = ing.ingest_batch(
                [
                    {
                        "content_node_id": node_id,
                        "content_type": ctype,
                        "title": title,
                        "body": body,
                        "author_login": user.get("login"),
                        "author_id": user.get("id"),
                        "author_type": user.get("type"),
                        "issue_number": issue_number,
                        "updated_at": updated_at,
                        "is_minimized": is_minimized,
                        "is_deleted": is_deleted,
                        "url": url,
                    }
                ]
            )
            if res["safety_state_unavailable"] or not res["records"]:
                return False, "EXCLUDED", ""
            rec0 = res["records"][0]
            return True, str(rec0["automod_decision"]), str(rec0["body_sha256"])

        def _refilter_cached_snap(cached_snap: dict[str, Any]) -> dict[str, Any]:
            out = dict(cached_snap)
            out["offline_fallback"] = True
            out["safety_state_unavailable"] = safety_unavailable
            out["moderation_freshness"] = freshness
            if safety_unavailable:
                out["recent_activity"] = []
                out["contributors"] = []
                out["issues"] = [
                    {**iss, "recent_notes": []}
                    for iss in (cached_snap.get("issues") or [])
                    if isinstance(iss, Mapping)
                ]
                return out

            def _cached_item_ok(item: Mapping[str, Any]) -> bool:
                nid = str(item.get("content_node_id") or "").strip()
                sha = str(item.get("content_sha256") or "").strip()
                rev = str(item.get("revision") or item.get("updated_utc") or item.get("timestamp_utc") or "")
                if q_index is not None and automod_qcheck is not None and nid and sha:
                    if automod_qcheck(nid, sha, q_index):
                        return False
                if enforce_clearance and has_clear_fn is not None:
                    ok, _ = has_clear_fn(
                        content_node_id=nid,
                        content_sha256=sha,
                        revision=rev,
                        clearance_index=c_index,
                        quarantine_index=q_index,
                        repository_id=self.repository_id,
                        expected_policy_version=expected_policy_version,
                        now_utc=now_utc,
                    )
                    return bool(ok)
                return True

            out["recent_activity"] = [
                it for it in (cached_snap.get("recent_activity") or [])
                if isinstance(it, Mapping) and _cached_item_ok(it)
            ]
            refiltered_issues: list[dict[str, Any]] = []
            for iss in (cached_snap.get("issues") or []):
                if not isinstance(iss, Mapping):
                    continue
                if enforce_clearance and has_clear_fn is not None and not _cached_item_ok(iss):
                    continue
                iss_copy = dict(iss)
                iss_copy["recent_notes"] = [
                    n for n in (iss.get("recent_notes") or [])
                    if isinstance(n, Mapping) and _cached_item_ok(n)
                ]
                refiltered_issues.append(iss_copy)
            out["issues"] = refiltered_issues
            return out

        # Load previous snapshot (if present) for fail-closed cached note reuse on unchanged issues.
        prev_by_num: dict[int, Mapping[str, Any]] = {}
        prev_clr_scan = ""
        prev_ledger_sha = ""
        sp_existing = Path(snapshot_path)
        if sp_existing.is_file():
            try:
                prev_doc = json.loads(sp_existing.read_text(encoding="utf-8"))
                if isinstance(prev_doc, Mapping):
                    prev_clr_scan = str(prev_doc.get("last_clearance_scan_utc") or "")
                    prev_ledger_sha = str(prev_doc.get("verified_ledger_sha256") or "")
                    for prow in prev_doc.get("issues") or []:
                        if isinstance(prow, Mapping) and type(prow.get("issue_number")) is int:
                            prev_by_num[int(prow["issue_number"])] = prow
            except (OSError, json.JSONDecodeError, UnicodeDecodeError):
                prev_by_num = {}
        elif isinstance(self._cache.get("snapshot"), Mapping):
            c_prev = self._cache["snapshot"]
            prev_clr_scan = str(c_prev.get("last_clearance_scan_utc") or "")
            prev_ledger_sha = str(c_prev.get("verified_ledger_sha256") or "")
            for prow in c_prev.get("issues") or []:
                if isinstance(prow, Mapping) and type(prow.get("issue_number")) is int:
                    prev_by_num[int(prow["issue_number"])] = prow
        cur_clr_scan = str((c_index or {}).get("last_scan_utc") or "")
        cur_reconciled_pub = int((c_index or {}).get("reconciled_publication_count") or 0)
        allow_recovery_refetch = bool(
            (cur_reconciled_pub > 0 and cur_clr_scan and cur_clr_scan != prev_clr_scan)
            or (verified_ledger_sha256 and verified_ledger_sha256 != prev_ledger_sha)
        )

        def _cached_note_ok(item: Mapping[str, Any]) -> bool:
            nid = str(item.get("content_node_id") or "").strip()
            sha = str(item.get("content_sha256") or "").strip()
            rev = str(item.get("revision") or item.get("updated_utc") or item.get("timestamp_utc") or "")
            if q_index is not None and automod_qcheck is not None and nid and sha:
                if automod_qcheck(nid, sha, q_index):
                    return False
            if enforce_clearance and has_clear_fn is not None:
                ok, _ = has_clear_fn(
                    content_node_id=nid,
                    content_sha256=sha,
                    revision=rev,
                    clearance_index=c_index,
                    quarantine_index=q_index,
                    repository_id=self.repository_id,
                    expected_policy_version=expected_policy_version,
                    now_utc=now_utc,
                )
                return bool(ok)
            return True

        try:
            # Avoid hitting real network when a test subclass overrides fetch_issue without bulk.
            live_by_num: dict[int, dict[str, Any]] | None = None
            recovery_refetches = 0
            max_recovery_refetch = 60
            uses_custom_fetch = type(self).fetch_issue is not GitHubResearchIssuesClient.fetch_issue
            if not uses_custom_fetch:
                try:
                    live_by_num = self.fetch_open_issues_bulk()
                except ResearchIssueError as bulk_exc:
                    # Only fall back per-issue on non-rate-limit endpoint misses (e.g. minimal mock transport).
                    msg = str(bulk_exc)
                    if "HTTP 403" in msg or "HTTP 429" in msg:
                        raise
                    live_by_num = None

            ordered_entries = [
                e for e in (reg.get("issues") or []) if isinstance(e, Mapping) and e.get("issue_number")
            ]
            if live_by_num is not None:
                ordered_entries.sort(
                    key=lambda e: str((live_by_num.get(int(e["issue_number"])) or {}).get("updated_at") or ""),
                    reverse=True,
                )
            for entry in ordered_entries:
                num = int(entry["issue_number"])
                live = live_by_num.get(num) if live_by_num is not None else None
                prev_issue = prev_by_num.get(num)
                if live is None:
                    if str(entry.get("status") or "").lower() == "closed" and prev_issue is not None:
                        if not safety_unavailable and _cached_note_ok(prev_issue):
                            kept_notes = [
                                dict(n)
                                for n in (prev_issue.get("recent_notes") or [])
                                if isinstance(n, Mapping) and _cached_note_ok(n)
                            ]
                            iss_copy = dict(prev_issue)
                            iss_copy["recent_notes"] = kept_notes
                            issues_out.append(iss_copy)
                            recent.extend(kept_notes)
                        else:
                            excluded_count += 1
                        continue
                    live = self.fetch_issue(num)
                iss_node_id = str(entry.get("issue_node_id") or live.get("node_id") or f"issue-{num}")
                iss_title_raw = str(live.get("title") or entry.get("title") or "")
                iss_body_raw = str(live.get("body") or "")
                iss_updated = str(live.get("updated_at") or live.get("created_at") or "")
                iss_url = str(entry.get("url") or live.get("html_url") or "")
                iss_ok, _iss_status, iss_sha = _screen_entry(
                    node_id=iss_node_id,
                    ctype="issue",
                    title=iss_title_raw,
                    body=iss_body_raw,
                    user=live.get("user") if isinstance(live.get("user"), Mapping) else {},
                    updated_at=iss_updated,
                    is_minimized=bool(live.get("is_minimized", False)),
                    is_deleted=bool(live.get("is_deleted", False)),
                    url=iss_url,
                )
                if not iss_ok:
                    excluded_count += 1
                    continue

                live_ccount = live.get("comments")
                reused_notes: list[dict[str, Any]] | None = None
                if type(live_ccount) is int and live_ccount == 0:
                    comments = []
                elif (
                    type(live_ccount) is int
                    and prev_issue is not None
                    and str(prev_issue.get("revision") or "") == iss_updated
                    and int(prev_issue.get("comment_count", -1)) == live_ccount
                ):
                    cached_ok = [
                        dict(n)
                        for n in (prev_issue.get("recent_notes") or [])
                        if isinstance(n, Mapping) and _cached_note_ok(n)
                    ]
                    if (
                        allow_recovery_refetch
                        and live_ccount > 0
                        and len(cached_ok) < min(live_ccount, 5)
                        and recovery_refetches < max_recovery_refetch
                    ):
                        # AutoMod reconciled or ledger advanced; re-fetch missing notes within a strict cap.
                        recovery_refetches += 1
                        comments = self.fetch_issue_comments(num)
                    else:
                        comments = []
                        reused_notes = cached_ok
                else:
                    comments = self.fetch_issue_comments(num)

                recent_comments: list[dict[str, Any]] = list(reused_notes) if reused_notes is not None else []
                if reused_notes is not None:
                    recent.extend(recent_comments)
                for c in comments:
                    user = c.get("user") or {}
                    login, uid, ver = validate_github_author(user.get("login"), user.get("id"))
                    body_raw = str(c.get("body") or "")
                    c_url = str(c.get("html_url") or entry.get("url") or "")
                    if not c_url.startswith("https://github.com/race-to-zero/"):
                        c_url = str(entry.get("url") or "")
                    c_node_id = str(c.get("node_id") or c.get("id") or f"ic-{num}")
                    c_updated = str(c.get("updated_at") or c.get("created_at") or "")
                    c_ok, c_status, c_sha = _screen_entry(
                        node_id=c_node_id,
                        ctype="issue_comment",
                        title="",
                        body=body_raw,
                        user=user if isinstance(user, Mapping) else {},
                        updated_at=c_updated,
                        is_minimized=bool(c.get("is_minimized", False) or c.get("isMinimized", False)),
                        is_deleted=bool(c.get("is_deleted", False)),
                        url=c_url,
                        issue_number=num,
                    )
                    if not c_ok:
                        excluded_count += 1
                        continue
                    tag = parse_optional_tag(body_raw)
                    parsed_ho = parse_community_handoff_from_body(
                        body_raw,
                        author_login=login if ver else None,
                        author_id=uid,
                        comment_id=str(c.get("id") or ""),
                        is_edited=bool(c.get("updated_at") and c.get("updated_at") != c.get("created_at")),
                    )
                    if parsed_ho and parsed_ho.get("valid"):
                        label = parsed_ho["contributor_label"]
                        ho = parsed_ho["handoff"]
                        contributors[ho.owner_id] = {
                            "owner_id": ho.owner_id,
                            "owner_handle": ho.owner_handle,
                            "label": label,
                        }
                        summary = _escape_plain_text(ho.summary_note, max_len=200)
                        tag = tag or ("NEGATIVE RESULT" if ho.negative_result else "HANDOFF")
                    else:
                        label = format_contributor_label(login, uid)
                        if ver and uid is not None and str(uid) not in contributors:
                            contributors[str(uid)] = {
                                "owner_id": str(uid),
                                "owner_handle": login,
                                "label": label,
                            }
                        summary = _escape_plain_text(body_raw, max_len=200)
                    item = {
                        "content_node_id": c_node_id,
                        "content_sha256": c_sha,
                        "revision": c_updated,
                        "updated_utc": c_updated,
                        "issue_number": num,
                        "race_id": str(entry["race_id"]),
                        "case_id": entry.get("case_id"),
                        "tag": tag,
                        "summary": summary,
                        "contributor_label": label,
                        "timestamp_utc": c_updated,
                        "url": c_url,
                        "automod_status": c_status,
                    }
                    recent_comments.append(item)
                    recent.append(item)

                recent_comments.sort(key=lambda r: r["timestamp_utc"], reverse=True)
                live_labels = [
                    str(lb["name"])
                    for lb in (live.get("labels") or [])
                    if isinstance(lb, Mapping) and lb.get("name")
                ]
                issues_out.append(
                    {
                        "repository_id": int(entry.get("repository_id", self.repository_id)),
                        "race_id": str(entry["race_id"]),
                        "spec_version": int(entry["spec_version"]),
                        "case_id": entry.get("case_id"),
                        "content_node_id": iss_node_id,
                        "content_sha256": iss_sha,
                        "issue_node_id": iss_node_id,
                        "issue_number": num,
                        "title": _escape_plain_text(iss_title_raw, max_len=160),
                        "url": iss_url,
                        "state": str(live.get("state") or entry.get("status") or "open"),
                        "labels": live_labels or list(entry.get("labels") or []),
                        "comment_count": int(live.get("comments", len(comments))),
                        "revision": iss_updated,
                        "updated_utc": iss_updated,
                        "recent_notes": recent_comments[:5],
                    }
                )
        except (OSError, urllib.error.URLError, ResearchIssueError):
            if self._cache.get("snapshot") is not None:
                refiltered = _refilter_cached_snap(dict(self._cache["snapshot"]))
                Path(snapshot_path).write_text(json.dumps(refiltered, indent=2) + "\n", encoding="utf-8")
                return refiltered
            raise

        recent.sort(key=lambda r: r["timestamp_utc"], reverse=True)
        snap = {
            "schema_version": "rtz-research-issues-snapshot-v1",
            "repository": self.repository,
            "repository_id": self.repository_id,
            "issues_url": f"https://github.com/{self.repository}/issues",
            "last_synced_utc": _utc_now_iso(),
            "offline_fallback": offline_fallback,
            "safety_state_unavailable": safety_unavailable,
            "moderation_freshness": freshness,
            "last_clearance_scan_utc": cur_clr_scan or None,
            "verified_ledger_sha256": verified_ledger_sha256 or None,
            "human_github_urls": human_github_urls[:50],
            "automod_excluded_count": excluded_count,
            "trust_notice": (
                f"{COMMUNITY_SAFETY_TAGLINE} "
                "Research issue prose and optional [TAG] labels are untrusted display-only data. "
                "They never establish verified records, points, closure, or workflow authority."
            ),
            "issues": issues_out,
            "recent_activity": recent[:max_recent_activity],
            "contributors": sorted(contributors.values(), key=lambda c: c["label"].lower()),
        }
        self._save_cache({"schema_version": "rtz-research-issues-cache-v1", "snapshot": snap})
        sp = Path(snapshot_path)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.write_text(json.dumps(snap, indent=2) + "\n", encoding="utf-8")
        return snap


def build_milestone1_dry_run_plan(
    *,
    open_races: Mapping[str, Any] | Sequence[Mapping[str, Any]],
    registry: Mapping[str, Any],
    headroom_report: Mapping[str, Any] | None = None,
    site_origin: str = DEFAULT_SITE_ORIGIN,
    repository_id: int = DEFAULT_REPOSITORY_ID,
) -> dict[str, Any]:
    """Build a zero-mutation dry-run plan for closing PROVEN_OPTIMAL & refreshing open issues."""
    origin = site_origin.rstrip("/")
    hr_by_case: dict[str, Mapping[str, Any]] = {}
    hr_by_race: dict[str, Mapping[str, Any]] = {}
    if isinstance(headroom_report, Mapping):
        if isinstance(headroom_report.get("by_race_id"), Mapping):
            for rid_k, rrow in headroom_report["by_race_id"].items():
                if not isinstance(rrow, Mapping):
                    continue
                hr_by_race[str(rid_k).strip().upper()] = rrow
                rcases = rrow.get("cases")
                if isinstance(rcases, Mapping):
                    for cid_k, crow in rcases.items():
                        if isinstance(crow, Mapping):
                            hr_by_case[str(cid_k).strip().upper()] = crow
                elif isinstance(rcases, list):
                    for crow in rcases:
                        if isinstance(crow, Mapping) and crow.get("case_id"):
                            hr_by_case[str(crow["case_id"]).strip().upper()] = crow
        for row in headroom_report.get("cases") or []:
            if isinstance(row, Mapping) and row.get("case_id"):
                hr_by_case[str(row["case_id"]).strip().upper()] = row
        for race_row in headroom_report.get("races") or []:
            if not isinstance(race_row, Mapping):
                continue
            for crow in race_row.get("cases") or []:
                if isinstance(crow, Mapping) and crow.get("case_id"):
                    hr_by_case[str(crow["case_id"]).strip().upper()] = crow

    # Enrich copies with headroom_status without mutating caller inputs.
    race_list = (
        list(open_races.get("races") or open_races.get("open_races") or [])
        if isinstance(open_races, Mapping)
        else list(open_races)
    )
    enriched_races: list[dict[str, Any]] = []
    for race in race_list:
        rc = dict(race)
        rkey = str(rc.get("race_id") or rc.get("id") or "").strip().upper()
        hr_r = hr_by_race.get(rkey)
        if hr_r is not None:
            for rfld in (
                "contract_classification",
                "executable_scope_note",
                "headroom_status",
                "headroom_note",
                "lifecycle_state",
                "lower_bound_axioms",
                "lower_bound_replay_command",
            ):
                if hr_r.get(rfld) is not None and rc.get(rfld) is None:
                    rc[rfld] = hr_r[rfld]
        new_cases = []
        for c in race.get("cases") or []:
            if isinstance(c, Mapping):
                cc = dict(c)
                cid = str(cc.get("case_id") or cc.get("id") or "").strip().upper()
                hr = hr_by_case.get(cid)
                if hr is not None:
                    for fld in (
                        "lifecycle_state",
                        "headroom_status",
                        "headroom_note",
                        "lower_bound",
                        "lower_bound_status",
                        "lower_bound_theorem",
                        "lower_bound_axioms",
                        "lower_bound_replay_command",
                        "axioms",
                        "replay_command",
                    ):
                        if hr.get(fld) is not None and cc.get(fld) is None:
                            cc[fld] = hr[fld]
                new_cases.append(cc)
            else:
                new_cases.append(c)
        rc["cases"] = new_cases
        enriched_races.append(rc)

    specs = build_canonical_issue_specs(enriched_races, repository_id=repository_id)
    to_close_optimal: list[dict[str, Any]] = []
    to_refresh_open: list[dict[str, Any]] = []
    missing_from_registry: list[dict[str, Any]] = []

    preview_client = GitHubResearchIssuesClient(
        repository=DEFAULT_REPOSITORY,
        repository_id=repository_id,
        permissions=ChatPermissions(),
        cache_path=None,
    )

    for spec in specs:
        entry = lookup_canonical_issue(
            registry,
            race_id=spec.race_id,
            spec_version=spec.spec_version,
            case_id=spec.case_id,
            repository_id=repository_id,
        )
        meta = spec.race_meta
        case_obj = meta.get("case") if isinstance(meta.get("case"), Mapping) else {}
        hs = str(case_obj.get("headroom_status") or meta.get("headroom_status") or "").strip()
        lc = str(case_obj.get("lifecycle_state") or meta.get("lifecycle_state") or "open").strip().lower()
        is_optimal = hs == "PROVEN_OPTIMAL" or lc in ("optimal", "formally_optimal")

        if entry is None or not entry.get("issue_number"):
            missing_from_registry.append(
                {"race_id": spec.race_id, "spec_version": spec.spec_version, "case_id": spec.case_id, "headroom_status": hs or None}
            )
            continue
        num = int(entry["issue_number"])
        if is_optimal:
            ub = case_obj.get("verified_best_cost", case_obj.get("reference_cost"))
            lb = case_obj.get("lower_bound")
            if lb is None:
                lb = ub if case_obj else meta.get("lower_bound", ub)
            thm = str(
                case_obj.get("lower_bound_theorem")
                or meta.get("lower_bound_theorem")
                or case_obj.get("lean_theorem")
                or meta.get("lean_theorem")
                or ""
            ).strip()
            axioms = (
                case_obj.get("lower_bound_axioms")
                or case_obj.get("axioms")
                or meta.get("lower_bound_axioms")
                or meta.get("axioms")
                or sorted(_STANDARD_LEAN_AXIOMS)
            )
            replay_cmd = str(
                case_obj.get("lower_bound_replay_command")
                or case_obj.get("replay_command")
                or meta.get("lower_bound_replay_command")
                or meta.get("replay_command")
                or "cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py"
            )
            plan = preview_client.close_optimal_issue(
                issue_number=num,
                formally_proved_optimal=True,
                theorem=thm,
                evidence_url=f"{origin}/races/{spec.race_id}/",
                solution_discoverer="Shipped reference (0 pts)",
                lower_bound_prover="Race to Zero Lean 4.14.0 formal lower-bound proof",
                axioms=axioms,
                replay_command=replay_cmd,
                archive_url=f"{origin}/archive/",
                upper_bound=int(ub) if isinstance(ub, int) and not isinstance(ub, bool) else None,
                lower_bound=int(lb) if isinstance(lb, int) and not isinstance(lb, bool) else None,
                attribution_note=f"Shipped reference (0 pts) — formally verified optimal under v{spec.spec_version} contract",
                dry_run=True,
            )
            to_close_optimal.append(
                {
                    "issue_number": num,
                    "race_id": spec.race_id,
                    "spec_version": spec.spec_version,
                    "case_id": spec.case_id,
                    "title": spec.title,
                    "theorem": thm,
                    "upper_bound": ub,
                    "lower_bound": lb,
                    "add_labels": plan["add_labels"],
                    "remove_labels": plan["remove_labels"],
                    "comment_body": plan["comment_body"],
                }
            )
        else:
            brief = render_managed_issue_brief(spec, site_origin=origin, issue_number=num)
            assert_no_closing_keywords(brief)
            to_refresh_open.append(
                {
                    "issue_number": num,
                    "race_id": spec.race_id,
                    "spec_version": spec.spec_version,
                    "case_id": spec.case_id,
                    "title": spec.title,
                    "contract_classification": meta.get("contract_classification"),
                    "executable_scope_note": meta.get("executable_scope_note"),
                    "headroom_status": hs or None,
                    "reference_sbean_url": f"{origin}/challenges/{spec.race_id}/v{spec.spec_version}/reference.sbean",
                    "managed_brief": brief,
                }
            )

    return {
        "schema_version": "rtz-milestone1-issues-dry-run-v1",
        "dry_run": True,
        "summary": {
            "close_optimal_count": len(to_close_optimal),
            "refresh_open_count": len(to_refresh_open),
            "missing_count": len(missing_from_registry),
        },
        "to_close_optimal": to_close_optimal,
        "to_refresh_open": to_refresh_open,
        "missing_from_registry": missing_from_registry,
    }
