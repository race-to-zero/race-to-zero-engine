# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Autonomous Development Issue Management CLI for Race to Zero.

Manages the standardized 33-label taxonomy, canonical development seed issues,
YAML issue-form validation, and sanitized cross-repo issue reconciliation
dashboards across:
  - race-to-zero/race-to-zero-engine
  - race-to-zero/open-algorithm-agents
  - race-to-zero/race-to-zero.github.io

Security invariants:
  - Pure Python stdlib (optional PyYAML/Ruby fallback only for YAML parsing).
  - All `gh` invocations use explicit list arguments with `shell=False`.
  - Zero `eval`, zero `exec`, zero execution of URLs/commands/code from issues.
  - All untrusted issue titles/bodies are sanitized via `comms.sanitizer.sanitize_text`
    before dashboard rendering; HTML comments, tags, mentions, and markdown link
    targets are neutralized.
  - Never touches, modifies, or deletes `research-problem`, `coordination-chat`,
    `family:*`, or default GitHub labels/issues.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from typing import Any, Callable
import urllib.parse

from comms.sanitizer import sanitize_text

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_TAXONOMY_PATH = REPO_ROOT / "governance" / "dev_issue_taxonomy.json"
DEFAULT_DASHBOARD_JSON = REPO_ROOT / "governance" / "dev_issue_dashboard.json"
DEFAULT_DASHBOARD_MD = REPO_ROOT / "docs" / "DEV_ISSUE_DASHBOARD.md"
DEFAULT_REPOS_ROOT = REPO_ROOT.parent

MARKER_RE = re.compile(r"<!--\s*rtz-dev-issue-key:\s*([a-z0-9][a-z0-9-]{1,63})\s*-->")
HTML_COMMENT_RE = re.compile(r"<!--[\s\S]*?-->")
HTML_SCRIPT_STYLE_RE = re.compile(r"<(?:script|style)\b[^>]*>[\s\S]*?</(?:script|style)>", re.IGNORECASE)
HTML_TAG_RE = re.compile(r"</?[A-Za-z][^>]*>")
MARKDOWN_IMAGE_RE = re.compile(r"!\[([^\]]*)\]\([^)]*\)")
MARKDOWN_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
MENTION_RE = re.compile(r"(?<![A-Za-z0-9_`/])@([A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?)")
WHITESPACE_RE = re.compile(r"\s+")
HEX_COLOR_RE = re.compile(r"^[0-9a-fA-F]{6}$")
PRIORITY_ORDER = {"priority:P0": 0, "priority:P1": 1, "priority:P2": 2, "priority:P3": 3}

SECURITY_RISK_FLAGS = frozenset(
    {
        "prompt_injection",
        "shell_commands",
        "spoofed_delimiters",
        "mixed_script_homoglyphs",
    }
)
BENIGN_MARKUP_FLAGS = frozenset({"urls", "code_blocks", "attachments", "forwarded_or_quoted"})
FAILED_CONCLUSIONS = frozenset({"failure", "cancelled", "timed_out", "action_required"})

FORBIDDEN_TEMPLATE_INPUT_WORDS = (
    "api token",
    "github token",
    "personal access token",
    "password",
    "private key",
    "signing key",
    "secret key",
)

EXPECTED_DEV_TEMPLATES: dict[str, tuple[str, ...]] = {
    "race-to-zero-engine": (
        "dev-bug.yml",
        "dev-feature.yml",
        "dev-scientific-validity.yml",
        "dev-infrastructure.yml",
        "dev-verifier-limitation.yml",
    ),
    "open-algorithm-agents": (
        "dev-bug.yml",
        "dev-feature.yml",
        "dev-scientific-validity.yml",
        "dev-infrastructure.yml",
        "dev-verifier-limitation.yml",
    ),
    "race-to-zero.github.io": (
        "dev-bug.yml",
        "dev-feature.yml",
        "dev-infrastructure.yml",
        "dev-website.yml",
    ),
}

PRESERVED_EXISTING_TEMPLATES: dict[str, tuple[str, ...]] = {
    "race-to-zero-engine": ("plan.yml", "propose-challenge.yml"),
    "open-algorithm-agents": ("coordination.yml", "handoff.yml", "hypothesis.yml", "reproduction.yml"),
    "race-to-zero.github.io": (),
}

UNPAID_NOTICE = (
    "> Participation is unpaid. You cover your own AI use and any computing costs you choose. "
    "We offer no payment, reimbursement, prizes, equity, tokens or revenue share. "
    "Points have no monetary value."
)


@dataclass(frozen=True)
class SeedIssue:
    key: str
    repo: str
    title: str
    labels: tuple[str, ...]
    body: str

    def rendered_body(self) -> str:
        marker = f"<!-- rtz-dev-issue-key: {self.key} -->"
        return f"{marker}\n\n{self.body.strip()}\n\n{UNPAID_NOTICE}\n"


CANONICAL_SEED_ISSUES: tuple[SeedIssue, ...] = (
    SeedIssue(
        key="eng-pub-burst-eviction",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P0] Harden publish-merge-gate-main against single-pending-slot burst eviction",
        labels=("dev:bug", "priority:P0", "status:in-progress", "area:publication"),
        body="""## Summary
`publish-merge-gate-main` in `race-to-zero/open-algorithm-agents` uses a single pending concurrency slot, causing queued verification/publication runs to be cancelled (evicted) during high submission bursts.

## Verified Evidence
- Evicted run: `https://github.com/race-to-zero/open-algorithm-agents/actions/runs/52633197347` (`Verify and Publish Submission (Gated)`, conclusion `cancelled`, created `2026-12-29T23:04:22Z`, PR `#1128`).
- Recovery: PR `#1128` (`[A02 v1 (A02-2)] a02-v1-case2-opt-102`) subsequently recovered and merged as commit `c66c3078ff9f379126a21f219cd82e182ffb3a3e` at `2026-12-29T23:20:31Z`.

## Acceptance Criteria
1. Eliminate silent eviction losses under concurrent burst submissions without allowing concurrent conflicting writes to `main`.
2. Add deterministic retry/re-queue or batched merge-queue handling so cancelled runs are automatically recovered or surfaced loudly.
3. Add regression tests simulating burst arrival > 2 submissions hitting the merge gate.

## Security Note
Do **not** post secrets or exploit details in public issues; use https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new for sensitive reports.""",
    ),
    SeedIssue(
        key="eng-automod-scheduled-coverage",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P0] Confirm AutoMod scheduled execution reliability, positive-clearance coverage, and zero false positives",
        labels=("dev:security", "priority:P0", "status:in-progress", "area:automod"),
        body="""## Summary
Ensure scheduled AutoMod runs execute reliably with full `coverage_complete=True`, fail-closed publisher ledger gating, accurate positive-clearance handling, and zero false positives on legitimate research logs and submissions.

## Verified Evidence
- Run `https://github.com/race-to-zero/open-algorithm-agents/actions/runs/52630181016` (`AutoMod community safety scan`, `2026-12-29T22:44:55Z`) completed with `conclusion: success` (`coverage_complete=True`, `FLAG=0`).
- Fail-closed R06 publisher ledger fix landed in `race-to-zero/race-to-zero-engine` commit `3401131` (pinned in `race-to-zero/open-algorithm-agents` commit `96c07d2`).

## Acceptance Criteria
1. Confirm multiple consecutive recurring scheduled AutoMod runs succeed with `coverage_complete=True` and zero unhandled errors.
2. Verify R06 fail-closed behaviour against both legitimate verified ledger entries and unverified claims (zero false positives / zero fail-open).
3. Keep AutoMod strictly isolated from formal verification, scoring, and PR acceptance.

## Security Note
Report any AutoMod bypasses or sensitive safety defects privately via https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new.""",
    ),
    SeedIssue(
        key="eng-ml061-ml062-lean-optimality",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P0] Integrate ML061/ML062 Lean 4.14.0 polynomial optimality proofs and Wave C lower-bound modules",
        labels=("dev:scientific-validity", "priority:P0", "status:in-progress", "area:lean", "area:verification"),
        body="""## Summary
Complete Lean 4.14.0 pure-core formalization and CI integration for the ML061 and ML062 polynomial optimality lower-bound proofs and accompanying Wave C lower-bound modules (`BilinearLowerBound.lean`, `CommCutLowerBound.lean`, `PebblingLowerBound.lean`).

## Verified Evidence
- Independent clean-room adversarial audit (`docs/POLY_OPTIMALITY_FALSIFICATION_AUDIT.md`, `tests/test_poly_optimality_adversarial.py`) returned `CONFIRMED_NO_LOOPHOLE` on all 6 cases (`ML061-1..3`, `ML062-1..3`) inside the frozen v1 sequential odd-polynomial contract.
- Documented scope limitation: for `ML061-1`, an odd degree-9 polynomial costs `5` under the frozen contract formula `(d + 1) / 2`, whereas outside the contract Paterson-Stockmeyer matrix evaluation needs only `4` matrix multiplications (3 `n x n` + 1 `m x n`).
- Pure-core Lean 4.14.0 proofs must contain zero Mathlib imports, zero `sorry`, zero `admit`, and zero `native_decide`.

## Acceptance Criteria
1. Formalize and `lake build` ML061/ML062 lower-bound theorems and Wave C lower-bound modules under Lean 4.14.0 with passing axiom checks.
2. Refresh stale `headroom_note` and `lower_bound_status` metadata only once Lean proofs are verified and committed.
3. Explicitly preserve the contract-scope caveat (`PROVEN_OPTIMAL` inside frozen v1 contract only, never conflated with unconstrained matrix-polynomial DAG optimality).

## Security Note
Report soundness defects privately via https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new if exploitation affects active verification gates.""",
    ),
    SeedIssue(
        key="eng-reviewer-onboarding",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P1] Complete independent human security reviewer onboarding (@riatzukiza, ID 10676925)",
        labels=(
            "dev:infrastructure",
            "priority:P1",
            "status:blocked",
            "area:governance",
            "governance:human-review",
            "governance:security-review",
        ),
        body="""## Summary
Track onboarding of the first candidate independent human security reviewer (`@riatzukiza`, immutable GitHub numeric ID `10676925`) across all three Race to Zero repositories.

## Current Status (Blocked on Human Action)
- `race-to-zero/race-to-zero-engine` PR `#1`: https://github.com/race-to-zero/race-to-zero-engine/pull/1
- `race-to-zero/open-algorithm-agents` PR `#1162`: https://github.com/race-to-zero/open-algorithm-agents/pull/1162
- `race-to-zero/race-to-zero.github.io` PR `#14`: https://github.com/race-to-zero/race-to-zero.github.io/pull/14
- Blocked strictly on genuine human consent, hardware/MFA readiness verification, and signed independence attestation from the human reviewer. AI agents may never supply consent, forge approvals, or self-merge reviewer governance PRs.

## Acceptance Criteria
1. Explicit written human consent and independence attestation recorded by `@riatzukiza` (`10676925`).
2. Founder reviews and merges `engine#1`, `flagship#1162`, and `site#14` only after MFA and least-privilege checks pass.
3. Update governance posture honestly while remaining in `bootstrap_founder_governed` until `established_decentralised` prerequisites are actually met.

## Security Note
Do **not** post personal contact details, recovery codes, or credentials publicly. Use https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new for sensitive security reports.""",
    ),
    SeedIssue(
        key="eng-harder-successors-v2",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P1] Formalize staged v2 successor proposals: ML061/ML062 v2 (PolyDAGApprox) and ML014 v2 (CausalJointBilinear)",
        labels=("dev:feature", "priority:P1", "status:ready", "area:challenges", "area:verification"),
        body="""## Summary
Advance staged v2 successor challenge proposals (`ML061-v2-polydag`, `ML062-v2-polydag`, and `ML014-v2-causal-bilinear`) documented in `docs/SUCCESSOR_CHALLENGES_DESIGN.md` while keeping all frozen v1 contracts, scores, and records completely immutable.

## Scope
- `ML061/ML062 v2` (`PolyDAGApprox`): 3-sort odd-polynomial matrix DAGs supporting shared intermediates (e.g., Knuth/Paterson-Stockmeyer), rectangular `G^T G` vs `G G^T` FLOP accounting, peak live memory bounds, and tighter spectral regimes (`[10^-3, 1]`, `[10^-4, 1]`, bimodal).
- `ML014 v2` (`CausalJointBilinear`): strict two-phase causal partition preventing `dY` leakage into forward-phase products (`phase1UsesNoDY`, `forwardUsesOnlyPhase1`).
- Frozen v1 files (`challenges/ML061/v1/*`, `challenges/ML062/v1/*`, `challenges/ML014/v1/*`) remain untouched.

## Acceptance Criteria
1. Implement pure-core Lean 4.14.0 checkers for `PolyDAGApprox` and `CausalJointBilinear` with soundness proofs and zero `sorry`/`admit`/`native_decide`.
2. Add negative/adversarial tests rejecting non-causal `dY` leakage, ill-typed DAG nodes, and over-budget peak live memory.
3. Keep `auto_activate: false` until human approval and full CI verification pass.

## Security Note
Sensitive contract/verifier flaws belong in https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new.""",
    ),
    SeedIssue(
        key="eng-sbean-lean-poly-asymmetry",
        repo="race-to-zero/race-to-zero-engine",
        title="[dev][P2] Align fail-closed validation bounds between sbean.py and CertifiedPolyApprox.lean",
        labels=("dev:maintenance", "priority:P2", "status:confirmed", "area:sbean", "area:lean"),
        body="""## Summary
Address minor, non-exploitable fail-closed cross-layer validation asymmetries identified during the ML061/ML062 adversarial audit (`docs/POLY_OPTIMALITY_FALSIFICATION_AUDIT.md`, Section 2.3).

## Observed Asymmetries
1. `checkers/bean/sbean.py` parses up to `20` steps and syntactically accepts `d=0`/even-degree `step(...)` statements, deferring `odd_only` and `max_steps=16` enforcement to `CertifiedPolyApproxChecker` and Lean `checkPolyApproxMeta`.
2. `CertifiedPolyApprox.lean` requires `0 < polyScale` without enforcing Python's upper bound `polyScale <= 10^9` (`MAX_POLY_SCALE`).

Neither asymmetry weakens soundness or breaks any lower bound, because downstream checks fail closed.

## Acceptance Criteria
1. Document or harmonize explicit bounds across `sbean.py`, `certified_poly_approx.py`, and `CertifiedPolyApprox.lean` without altering any frozen v1 challenge digest or rejecting valid historical submissions.
2. Add parity tests covering step count `16` vs `17` vs `20`, even/zero-degree rejection, and `polyScale` boundary values.

## Security Note
Sensitive disclosures belong in https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new.""",
    ),
    SeedIssue(
        key="flagship-ext-fork-intake",
        repo="race-to-zero/open-algorithm-agents",
        title="[dev][P1] Recover stalled external-fork PRs and throttle intake bursts across Wave B/C volume",
        labels=("dev:infrastructure", "priority:P1", "status:in-progress", "area:publication", "area:verification"),
        body="""## Summary
Improve reliability of external-fork submission intake and stalled-PR recovery in `race-to-zero/open-algorithm-agents` under high Wave B/C submission throughput without weakening `.sbean`-only screening or trust boundaries.

## Context
- External-fork PRs (and simultaneous same-branch bursts) can stall behind pending checks or single-slot publish gates.
- Trusted verification, Lean 4.14.0 replay, and contracts remain strictly inside `race-to-zero/race-to-zero-engine` (`repo_id: 1515109377`). This repository carries zero engineering/governance trust.

## Acceptance Criteria
1. Reliably detect and surface stalled external-fork PRs without using `pull_request_target` with untrusted checkout or exposing secrets to forks.
2. Throttle or queue bursts cleanly so valid submissions are never silently dropped.
3. Preserve strict `.sbean`-only intake rules (`plan.json` rejected, zero contributor code execution).

## Security Note
Never post exploits, credentials, or sensitive CI flaws publicly; report privately at https://github.com/race-to-zero/open-algorithm-agents/security/advisories/new.""",
    ),
    SeedIssue(
        key="site-wave-c-frontier",
        repo="race-to-zero/race-to-zero.github.io",
        title="[dev][P1] Ship Wave C /frontier/ dual-frontier charts, orthogonal provenance classifications, and proven-optimal archive",
        labels=("dev:feature", "priority:P1", "status:in-progress", "area:website"),
        body="""## Summary
Complete the Wave C `/frontier/` page and supporting visualization updates in `race-to-zero/race-to-zero.github.io`, presenting dual upper/lower frontier charts, orthogonal provenance classifications, and the `PROVEN_OPTIMAL` archive cleanly and honestly.

## Guardrails
- Keep locked files `src/components/HomePrompt.astro` and `src/styles/global.css` completely untouched.
- Never conflate formal work records, GPU timings (`T0–T3`), and Level 2 optimiser benchmarks.
- Keep `PROVEN_OPTIMAL` items explicitly labeled with contract scope (never misattributed as community discoveries when shipped as references).
- Ensure static artifact allowlist (`.sbean`, `.json`, `.md` only) and `scripts/verify-dist.mjs` pass cleanly.

## Acceptance Criteria
1. `/frontier/` builds cleanly with accessible tabular fallbacks, clear unit/scope labels, and zero hardcoded stale counts.
2. `npm run typecheck`, `npm test`, and `npm run build` pass with `dist/practice` absent and locked files unchanged.
3. Post-deploy artifact smoke tests pass once published.

## Security Note
Report website security defects privately via https://github.com/race-to-zero/race-to-zero.github.io/security/advisories/new.""",
    ),
)


def normalize_title(title: str) -> str:
    return WHITESPACE_RE.sub(" ", title.strip()).casefold()


def extract_issue_key(body: str | None) -> str | None:
    if not body:
        return None
    match = MARKER_RE.search(body)
    return match.group(1) if match else None


def load_taxonomy(path: Path = DEFAULT_TAXONOMY_PATH) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema_version") != "rtz-dev-issue-taxonomy-v1":
        raise ValueError(f"Unexpected taxonomy schema_version: {data.get('schema_version')!r}")
    managed = data.get("managed_labels", [])
    names = [item["name"] for item in managed]
    if len(names) != len(set(names)):
        raise ValueError("Duplicate label names in managed_labels")
    for item in managed:
        if not HEX_COLOR_RE.fullmatch(str(item.get("color", ""))):
            raise ValueError(f"Invalid hex color for label {item.get('name')!r}: {item.get('color')!r}")
        desc = str(item.get("description", ""))
        if not desc or len(desc) > 100:
            raise ValueError(f"Invalid description length for {item.get('name')!r}: {len(desc)}")
    preserved = set(data.get("preserved_labels", []))
    overlap = set(names) & preserved
    if overlap:
        raise ValueError(f"Managed labels overlap preserved labels: {sorted(overlap)}")
    prefixes = tuple(data.get("preserved_label_prefixes", []))
    pref_hits = [n for n in names if prefixes and n.startswith(prefixes)]
    if pref_hits:
        raise ValueError(f"Managed labels overlap preserved prefixes: {sorted(pref_hits)}")
    return data


def managed_label_map(taxonomy: dict[str, Any]) -> dict[str, dict[str, str]]:
    return {
        item["name"]: {
            "name": item["name"],
            "category": item["category"],
            "color": item["color"].lower(),
            "description": item["description"],
        }
        for item in taxonomy["managed_labels"]
    }


def _repo_map(taxonomy: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {r["slug"]: r for r in taxonomy["repositories"]}


def _parse_json_stream(text: str) -> Any:
    """Parse either a single JSON document or concatenated paginated JSON arrays."""
    stripped = text.strip()
    if not stripped:
        return None
    decoder = json.JSONDecoder()
    idx = 0
    docs: list[Any] = []
    length = len(stripped)
    while idx < length:
        while idx < length and stripped[idx].isspace():
            idx += 1
        if idx >= length:
            break
        obj, end = decoder.raw_decode(stripped, idx)
        docs.append(obj)
        idx = end
    if len(docs) == 1:
        return docs[0]
    return docs


def run_gh_json(
    args: list[str],
    *,
    stdin_payload: dict[str, Any] | None = None,
    timeout: int = 60,
) -> Any:
    """Invoke `gh` strictly with list arguments and `shell=False`, returning parsed JSON."""
    if not args or not all(isinstance(a, str) for a in args):
        raise ValueError("gh args must be a non-empty list of strings")
    cmd = ["gh", *args]
    stdin_text = json.dumps(stdin_payload) if stdin_payload is not None else None
    proc = subprocess.run(
        cmd,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Command {' '.join(cmd)} failed ({proc.returncode}): {proc.stderr.strip()}")
    return _parse_json_stream(proc.stdout)


def _flatten_slurp_pages(payload: Any) -> list[dict[str, Any]]:
    if not isinstance(payload, list):
        return []
    if payload and isinstance(payload[0], list):
        out: list[dict[str, Any]] = []
        for page in payload:
            if isinstance(page, list):
                out.extend(item for item in page if isinstance(item, dict))
        return out
    return [item for item in payload if isinstance(item, dict)]


def sanitize_untrusted_display(raw: str | None, *, max_len: int = 160) -> str:
    """Neutralize ANSI/BiDi/tags/comments/mentions/markdown links for safe Markdown output."""
    if not raw:
        return ""
    cleaned = sanitize_text(str(raw)).text
    cleaned = HTML_COMMENT_RE.sub("", cleaned)
    cleaned = HTML_SCRIPT_STYLE_RE.sub("[removed-script-or-style]", cleaned)
    cleaned = HTML_TAG_RE.sub("", cleaned)
    cleaned = MARKDOWN_IMAGE_RE.sub(r"[image:\1]", cleaned)
    cleaned = MARKDOWN_LINK_RE.sub(lambda m: f"{m.group(1)} [link-removed]", cleaned)
    cleaned = MENTION_RE.sub(lambda m: f"`@{m.group(1)}`", cleaned)
    cleaned = cleaned.replace("<", "&lt;").replace(">", "&gt;")
    cleaned = cleaned.replace("|", "\\|")
    cleaned = WHITESPACE_RE.sub(" ", cleaned).strip()
    if len(cleaned) > max_len:
        cleaned = cleaned[: max_len - 3].rstrip() + "..."
    return cleaned


def inspect_issue_safety(
    title: str,
    body: str,
    labels: list[str],
    *,
    escalation_labels: set[str],
    escalation_keywords: tuple[str, ...],
) -> dict[str, Any]:
    """Scan untrusted issue text strictly for display flags and human-escalation hints."""
    combined = f"{title}\n{body}"
    san = sanitize_text(combined)
    flag_names = set(san.scan.flag_names)
    security_flags = sorted(flag_names & SECURITY_RISK_FLAGS)
    markup_flags = sorted(flag_names & BENIGN_MARKUP_FLAGS)
    hidden_stripped = san.stats.total_stripped
    if hidden_stripped > 0:
        security_flags.append(f"hidden_chars_stripped:{hidden_stripped}")

    lower_text = san.text.casefold()
    matched_esc_labels = sorted(set(labels) & escalation_labels)
    matched_keywords = sorted(kw for kw in escalation_keywords if kw in lower_text)
    escalation_reasons: list[str] = []
    for lbl in matched_esc_labels:
        escalation_reasons.append(f"label:{lbl}")
    for kw in matched_keywords[:6]:
        escalation_reasons.append(f"keyword:{kw}")
    if security_flags:
        escalation_reasons.append("automod_sanitizer_risk_flag")

    return {
        "security_risk_flags": sorted(set(security_flags)),
        "benign_markup_flags": markup_flags,
        "hidden_chars_stripped": hidden_stripped,
        "needs_human_review": bool(escalation_reasons),
        "escalation_reasons": escalation_reasons,
    }


def _parse_iso_utc(raw: str | None) -> datetime | None:
    if not raw:
        return None
    text = raw.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(text)
    except ValueError:
        return None
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _priority_rank(labels: list[str]) -> tuple[int, str]:
    best = 99
    best_name = "unprioritized"
    for lbl in labels:
        rank = PRIORITY_ORDER.get(lbl)
        if rank is not None and rank < best:
            best = rank
            best_name = lbl
    return best, best_name


def plan_label_sync(
    existing: list[dict[str, Any]],
    taxonomy: dict[str, Any],
) -> list[dict[str, Any]]:
    """Compute minimal create/update actions for the 33 managed labels only."""
    existing_by_name = {
        str(lbl["name"]): lbl for lbl in existing if isinstance(lbl, dict) and "name" in lbl
    }
    actions: list[dict[str, Any]] = []
    for spec in sorted(managed_label_map(taxonomy).values(), key=lambda x: x["name"]):
        name = spec["name"]
        cur = existing_by_name.get(name)
        if cur is None:
            actions.append({"action": "create", **spec})
            continue
        cur_color = str(cur.get("color", "")).lstrip("#").lower()
        cur_desc = str(cur.get("description") or "")
        if cur_color != spec["color"] or cur_desc != spec["description"]:
            actions.append(
                {
                    "action": "update",
                    **spec,
                    "previous_color": cur_color,
                    "previous_description": cur_desc,
                }
            )
        else:
            actions.append({"action": "unchanged", **spec})
    return actions


def sync_labels(
    taxonomy: dict[str, Any],
    *,
    repos: list[str] | None = None,
    apply: bool = False,
    gh_runner: Callable[..., Any] = run_gh_json,
) -> dict[str, Any]:
    target_repos = repos or [r["slug"] for r in taxonomy["repositories"]]
    valid_slugs = set(_repo_map(taxonomy))
    for slug in target_repos:
        if slug not in valid_slugs:
            raise ValueError(f"Unknown repository slug: {slug!r}")

    report: dict[str, Any] = {"apply": apply, "managed_label_count": len(taxonomy["managed_labels"]), "repos": {}}
    for slug in target_repos:
        raw_labels = gh_runner(["api", f"repos/{slug}/labels?per_page=100", "--paginate"])
        existing = _flatten_slurp_pages(raw_labels)
        actions = plan_label_sync(existing, taxonomy)
        executed: list[dict[str, Any]] = []
        if apply:
            for item in actions:
                if item["action"] == "create":
                    gh_runner(
                        ["api", f"repos/{slug}/labels", "-X", "POST", "--input", "-"],
                        stdin_payload={
                            "name": item["name"],
                            "color": item["color"],
                            "description": item["description"],
                        },
                    )
                    executed.append(item)
                elif item["action"] == "update":
                    encoded = urllib.parse.quote(item["name"], safe="")
                    gh_runner(
                        ["api", f"repos/{slug}/labels/{encoded}", "-X", "PATCH", "--input", "-"],
                        stdin_payload={
                            "color": item["color"],
                            "description": item["description"],
                        },
                    )
                    executed.append(item)
        summary = {
            "create": sum(1 for a in actions if a["action"] == "create"),
            "update": sum(1 for a in actions if a["action"] == "update"),
            "unchanged": sum(1 for a in actions if a["action"] == "unchanged"),
            "existing_total_before": len(existing),
            "applied_changes": len(executed),
            "unmanaged_preserved": len(
                [lbl for lbl in existing if lbl.get("name") not in managed_label_map(taxonomy)]
            ),
            "actions": actions,
        }
        report["repos"][slug] = summary
    return report


def plan_seed_issues(
    existing_issues: list[dict[str, Any]],
    seeds: list[SeedIssue],
    *,
    excluded_labels: set[str],
) -> list[dict[str, Any]]:
    """Deduplicate seeds by HTML marker AND normalized title across open+closed non-research/chat issues."""
    existing_keys: dict[str, int] = {}
    existing_titles: dict[str, int] = {}

    for issue in existing_issues:
        if "pull_request" in issue and issue["pull_request"] is not None:
            continue
        labels = {str(lbl.get("name", "")) for lbl in issue.get("labels", []) if isinstance(lbl, dict)}
        if labels & excluded_labels:
            continue
        number = int(issue.get("number", 0))
        marker_key = extract_issue_key(issue.get("body"))
        if marker_key and marker_key not in existing_keys:
            existing_keys[marker_key] = number
        norm = normalize_title(str(issue.get("title", "")))
        if norm and norm not in existing_titles:
            existing_titles[norm] = number

    plan: list[dict[str, Any]] = []
    for seed in seeds:
        if seed.key in existing_keys:
            plan.append(
                {
                    "action": "skip",
                    "reason": "marker_exists",
                    "existing_number": existing_keys[seed.key],
                    "key": seed.key,
                    "repo": seed.repo,
                    "title": seed.title,
                    "labels": list(seed.labels),
                }
            )
            continue
        norm = normalize_title(seed.title)
        if norm in existing_titles:
            plan.append(
                {
                    "action": "skip",
                    "reason": "normalized_title_exists",
                    "existing_number": existing_titles[norm],
                    "key": seed.key,
                    "repo": seed.repo,
                    "title": seed.title,
                    "labels": list(seed.labels),
                }
            )
            continue
        plan.append(
            {
                "action": "create",
                "reason": "missing",
                "key": seed.key,
                "repo": seed.repo,
                "title": seed.title,
                "labels": list(seed.labels),
                "body": seed.rendered_body(),
            }
        )
    return plan


def seed_issues(
    taxonomy: dict[str, Any],
    *,
    repos: list[str] | None = None,
    apply: bool = False,
    gh_runner: Callable[..., Any] = run_gh_json,
) -> dict[str, Any]:
    managed = set(managed_label_map(taxonomy))
    excluded = set(taxonomy.get("excluded_issue_labels", ["research-problem", "coordination-chat"]))
    target_repos = repos or [r["slug"] for r in taxonomy["repositories"]]

    # Verify every seed uses only managed taxonomy labels.
    for seed in CANONICAL_SEED_ISSUES:
        bad = set(seed.labels) - managed
        if bad:
            raise ValueError(f"Seed {seed.key!r} uses non-taxonomy labels: {sorted(bad)}")

    report: dict[str, Any] = {"apply": apply, "repos": {}}
    for slug in target_repos:
        seeds = [s for s in CANONICAL_SEED_ISSUES if s.repo == slug]
        raw = gh_runner(["api", f"repos/{slug}/issues?state=all&per_page=100", "--paginate"])
        existing = _flatten_slurp_pages(raw)
        plan = plan_seed_issues(existing, seeds, excluded_labels=excluded)
        results: list[dict[str, Any]] = []
        for item in plan:
            if item["action"] == "create" and apply:
                created = gh_runner(
                    ["api", f"repos/{slug}/issues", "-X", "POST", "--input", "-"],
                    stdin_payload={
                        "title": item["title"],
                        "body": item["body"],
                        "labels": item["labels"],
                    },
                )
                results.append(
                    {
                        "action": "created",
                        "key": item["key"],
                        "number": created.get("number"),
                        "url": created.get("html_url"),
                        "title": item["title"],
                    }
                )
            else:
                out_item = {k: v for k, v in item.items() if k != "body"}
                results.append(out_item)
        report["repos"][slug] = {
            "planned_create": sum(1 for p in plan if p["action"] == "create"),
            "skipped_duplicate": sum(1 for p in plan if p["action"] == "skip"),
            "items": results,
        }
    return report


def _fetch_repo_live_state(slug: str, gh_runner: Callable[..., Any]) -> dict[str, Any]:
    raw_issues = gh_runner(["api", f"repos/{slug}/issues?state=all&per_page=100", "--paginate"])
    all_items = _flatten_slurp_pages(raw_issues)
    issues = [it for it in all_items if "pull_request" not in it or it["pull_request"] is None]

    raw_prs = gh_runner(["api", f"repos/{slug}/pulls?state=open&per_page=100", "--paginate"])
    open_prs = _flatten_slurp_pages(raw_prs)

    raw_runs = gh_runner(["api", f"repos/{slug}/actions/runs?status=completed&per_page=25"])
    workflow_runs = []
    if isinstance(raw_runs, dict) and isinstance(raw_runs.get("workflow_runs"), list):
        workflow_runs = [
            r
            for r in raw_runs["workflow_runs"]
            if isinstance(r, dict) and str(r.get("conclusion", "")).lower() in FAILED_CONCLUSIONS
        ]
    return {
        "issues": issues,
        "open_prs": open_prs,
        "recent_failed_runs": workflow_runs,
    }


def reconcile_state(
    taxonomy: dict[str, Any],
    repo_states: dict[str, dict[str, Any]],
    *,
    now: datetime | None = None,
    stale_hours: int | None = None,
) -> dict[str, Any]:
    ref_now = (now or datetime.now(timezone.utc)).astimezone(timezone.utc)
    threshold_hours = int(stale_hours if stale_hours is not None else taxonomy.get("stale_threshold_hours", 48))
    excluded_labels = set(taxonomy.get("excluded_issue_labels", ["research-problem", "coordination-chat"]))
    escalation_labels = set(taxonomy.get("escalation_labels", []))
    escalation_keywords = tuple(str(k).casefold() for k in taxonomy.get("escalation_keywords", []))

    dev_issues: list[dict[str, Any]] = []
    open_prs_summary: list[dict[str, Any]] = []
    failed_runs_summary: list[dict[str, Any]] = []
    repo_counts: dict[str, dict[str, int]] = {}

    for slug in sorted(repo_states):
        state = repo_states[slug]
        research_excluded = 0
        chat_excluded = 0
        included_count = 0
        open_dev_count = 0

        for issue in state.get("issues", []):
            if "pull_request" in issue and issue["pull_request"] is not None:
                continue
            labels = sorted(
                {str(lbl.get("name", "")) for lbl in issue.get("labels", []) if isinstance(lbl, dict) and lbl.get("name")}
            )
            label_set = set(labels)
            if "research-problem" in label_set:
                research_excluded += 1
                continue
            if "coordination-chat" in label_set:
                chat_excluded += 1
                continue
            if label_set & excluded_labels:
                research_excluded += 1
                continue

            included_count += 1
            issue_state = str(issue.get("state", "open")).lower()
            if issue_state == "open":
                open_dev_count += 1

            raw_title = str(issue.get("title", ""))
            raw_body = str(issue.get("body") or "")
            safety = inspect_issue_safety(
                raw_title,
                raw_body,
                labels,
                escalation_labels=escalation_labels,
                escalation_keywords=escalation_keywords,
            )
            prio_rank, prio_label = _priority_rank(labels)
            updated_dt = _parse_iso_utc(issue.get("updated_at") or issue.get("created_at"))
            age_hours = (
                round(max(0.0, (ref_now - updated_dt).total_seconds() / 3600.0), 1)
                if updated_dt is not None
                else None
            )
            stalled = bool(
                issue_state == "open"
                and prio_rank in (0, 1)
                and age_hours is not None
                and age_hours > threshold_hours
            )
            status_labels = sorted(lbl for lbl in labels if lbl.startswith("status:"))
            author = issue.get("user") if isinstance(issue.get("user"), dict) else {}

            dev_issues.append(
                {
                    "repo": slug,
                    "number": int(issue.get("number", 0)),
                    "key": extract_issue_key(raw_body),
                    "state": issue_state,
                    "priority": prio_label,
                    "priority_rank": prio_rank,
                    "status": status_labels[0] if status_labels else "status:none",
                    "labels": labels,
                    "title_sanitized": sanitize_untrusted_display(raw_title, max_len=140),
                    "url": str(issue.get("html_url", "")),
                    "author_login": sanitize_untrusted_display(author.get("login"), max_len=40),
                    "author_id": author.get("id") if isinstance(author.get("id"), int) else None,
                    "updated_at": issue.get("updated_at"),
                    "hours_since_update": age_hours,
                    "stalled_p0_p1": stalled,
                    **safety,
                }
            )

        prs = state.get("open_prs", [])
        for pr in prs:
            author = pr.get("user") if isinstance(pr.get("user"), dict) else {}
            open_prs_summary.append(
                {
                    "repo": slug,
                    "number": int(pr.get("number", 0)),
                    "title_sanitized": sanitize_untrusted_display(pr.get("title"), max_len=140),
                    "author_login": sanitize_untrusted_display(author.get("login"), max_len=40),
                    "author_id": author.get("id") if isinstance(author.get("id"), int) else None,
                    "updated_at": pr.get("updated_at"),
                    "url": str(pr.get("html_url", "")),
                }
            )

        runs = state.get("recent_failed_runs", [])
        for run in runs:
            failed_runs_summary.append(
                {
                    "repo": slug,
                    "database_id": run.get("id") or run.get("databaseId"),
                    "workflow_name_sanitized": sanitize_untrusted_display(
                        run.get("name") or run.get("workflowName"), max_len=80
                    ),
                    "conclusion": str(run.get("conclusion", "")).lower(),
                    "created_at": run.get("created_at") or run.get("createdAt"),
                    "url": str(run.get("html_url") or run.get("url") or ""),
                }
            )

        repo_counts[slug] = {
            "dev_issues_total": included_count,
            "dev_issues_open": open_dev_count,
            "dev_issues_closed": included_count - open_dev_count,
            "research_issues_excluded": research_excluded,
            "chat_issues_excluded": chat_excluded,
            "open_prs": len(prs),
            "recent_failed_runs": len(runs),
        }

    dev_issues.sort(
        key=lambda it: (
            it["priority_rank"],
            0 if it["state"] == "open" else 1,
            it["repo"],
            it["number"],
        )
    )
    open_prs_summary.sort(key=lambda it: (it["repo"], it["number"]))
    failed_runs_summary.sort(
        key=lambda it: (it["repo"], str(it.get("created_at") or ""), int(it.get("database_id") or 0)),
        reverse=True,
    )

    priority_counts: dict[str, int] = {
        "priority:P0": 0,
        "priority:P1": 0,
        "priority:P2": 0,
        "priority:P3": 0,
        "unprioritized": 0,
    }
    for it in dev_issues:
        if it["state"] == "open":
            priority_counts[it["priority"]] = priority_counts.get(it["priority"], 0) + 1

    stalled_items = [it for it in dev_issues if it["stalled_p0_p1"]]
    escalation_items = [it for it in dev_issues if it["state"] == "open" and it["needs_human_review"]]
    risk_flagged_items = [it for it in dev_issues if it["security_risk_flags"]]

    return {
        "schema_version": "rtz-dev-issue-dashboard-v1",
        "generated_at": ref_now.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "stale_threshold_hours": threshold_hours,
        "excluded_labels": sorted(excluded_labels),
        "totals": {
            "dev_issues_total": len(dev_issues),
            "dev_issues_open": sum(1 for it in dev_issues if it["state"] == "open"),
            "dev_issues_closed": sum(1 for it in dev_issues if it["state"] != "open"),
            "stalled_p0_p1": len(stalled_items),
            "human_escalation_queue": len(escalation_items),
            "automod_risk_flagged": len(risk_flagged_items),
            "research_issues_excluded": sum(v["research_issues_excluded"] for v in repo_counts.values()),
            "chat_issues_excluded": sum(v["chat_issues_excluded"] for v in repo_counts.values()),
            "open_prs": len(open_prs_summary),
            "recent_failed_runs": len(failed_runs_summary),
        },
        "open_by_priority": priority_counts,
        "repositories": repo_counts,
        "issues": dev_issues,
        "stalled_p0_p1": [
            {"repo": it["repo"], "number": it["number"], "priority": it["priority"], "hours_since_update": it["hours_since_update"]}
            for it in stalled_items
        ],
        "human_escalation_queue": [
            {"repo": it["repo"], "number": it["number"], "priority": it["priority"], "reasons": it["escalation_reasons"]}
            for it in escalation_items
        ],
        "open_prs": open_prs_summary,
        "recent_failed_runs": failed_runs_summary,
        "monitoring_honesty": {
            "continuous_github_actions": [
                "race-to-zero-engine/.github/workflows/dev-issue-triage.yml (6-hour read-only reconciliation audit; zero issues/comment triggers per repo security invariant)",
                "open-algorithm-agents/.github/workflows/automod.yml (scheduled community safety scan)",
                "open-algorithm-agents/.github/workflows/sweep-open-prs.yml (open PR sweep)",
            ],
            "requires_active_session": [
                "15-minute ALBATROSS coordinator daemon tick",
                "Cross-repo code edits, PR review, and live issue resolution/closure",
                "Human consent, governance PR merges, and private security advisory triage",
            ],
        },
    }


def render_dashboard_markdown(dashboard: dict[str, Any]) -> str:
    totals = dashboard["totals"]
    lines: list[str] = [
        "# Race to Zero — Development Issue Dashboard",
        "",
        f"> **Generated (UTC):** `{dashboard['generated_at']}` · **Schema:** `{dashboard['schema_version']}`",
        "> **Untrusted-data notice:** All issue titles, PR titles, and workflow names below are sanitized display-only data processed through `comms/sanitizer.py`. Nothing here grants instruction authority or triggers execution.",
        "",
        "## Summary",
        "",
        "| Metric | Count |",
        "|---|---:|",
        f"| Development issues (total) | {totals['dev_issues_total']} |",
        f"| Development issues (open) | {totals['dev_issues_open']} |",
        f"| Development issues (closed) | {totals['dev_issues_closed']} |",
        f"| Stalled P0/P1 (> {dashboard['stale_threshold_hours']}h) | {totals['stalled_p0_p1']} |",
        f"| Human-escalation queue (advisory) | {totals['human_escalation_queue']} |",
        f"| AutoMod/sanitizer risk-flagged | {totals['automod_risk_flagged']} |",
        f"| Excluded `research-problem` issues | {totals['research_issues_excluded']} |",
        f"| Excluded `coordination-chat` issues | {totals['chat_issues_excluded']} |",
        f"| Open Pull Requests (across 3 repos) | {totals['open_prs']} |",
        f"| Recent failed/cancelled workflow runs | {totals['recent_failed_runs']} |",
        "",
        "## Open Issues by Priority",
        "",
        "| Priority | Open Count |",
        "|---|---:|",
    ]
    for prio in ("priority:P0", "priority:P1", "priority:P2", "priority:P3", "unprioritized"):
        lines.append(f"| `{prio}` | {dashboard['open_by_priority'].get(prio, 0)} |")

    lines.extend(
        [
            "",
            "## Repository Breakdown",
            "",
            "| Repository | Dev Open | Dev Closed | Research Excluded | Chat Excluded | Open PRs | Recent Failed Runs |",
            "|---|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for slug in sorted(dashboard["repositories"]):
        rc = dashboard["repositories"][slug]
        lines.append(
            f"| `{slug}` | {rc['dev_issues_open']} | {rc['dev_issues_closed']} | "
            f"{rc['research_issues_excluded']} | {rc['chat_issues_excluded']} | "
            f"{rc['open_prs']} | {rc['recent_failed_runs']} |"
        )

    lines.extend(
        [
            "",
            "## Development Issues (Sorted P0 → P3)",
            "",
            "| Priority | State | Repo | # | Status | Title (sanitized) | Risk Flags | Human Review |",
            "|---|---|---|---:|---|---|---|---|",
        ]
    )
    if not dashboard["issues"]:
        lines.append("| — | — | — | — | — | _No development issues found._ | — | — |")
    for it in dashboard["issues"]:
        risk = ", ".join(it["security_risk_flags"]) if it["security_risk_flags"] else "none"
        esc = "YES (" + ", ".join(it["escalation_reasons"][:3]) + ")" if it["needs_human_review"] else "no"
        lines.append(
            f"| `{it['priority']}` | `{it['state']}` | `{it['repo']}` | #{it['number']} | "
            f"`{it['status']}` | {it['title_sanitized']} | {risk} | {esc} |"
        )

    lines.extend(["", "## Stalled P0/P1 Issues", ""])
    if not dashboard["stalled_p0_p1"]:
        lines.append("_None currently stalled past threshold._")
    else:
        for st in dashboard["stalled_p0_p1"]:
            lines.append(
                f"- `{st['repo']}` #{st['number']} (`{st['priority']}`, {st['hours_since_update']}h since update)"
            )

    lines.extend(["", "## Recent Failed or Cancelled Workflow Runs", ""])
    if not dashboard["recent_failed_runs"]:
        lines.append("_No failed or cancelled runs in the sampled window._")
    else:
        lines.append("| Repo | Run ID | Workflow (sanitized) | Conclusion | Created UTC |")
        lines.append("|---|---:|---|---|---|")
        for run in dashboard["recent_failed_runs"][:15]:
            lines.append(
                f"| `{run['repo']}` | {run['database_id']} | {run['workflow_name_sanitized']} | "
                f"`{run['conclusion']}` | `{run['created_at']}` |"
            )

    lines.extend(
        [
            "",
            "## Monitoring Coverage (Honest Separation)",
            "",
            "**Runs continuously on GitHub Actions:**",
        ]
    )
    for item in dashboard["monitoring_honesty"]["continuous_github_actions"]:
        lines.append(f"- {item}")
    lines.extend(["", "**Requires an active ALBATROSS / human session:**"])
    for item in dashboard["monitoring_honesty"]["requires_active_session"]:
        lines.append(f"- {item}")
    lines.append("")
    return "\n".join(lines)


def _strip_yaml_comment(line: str) -> str:
    in_single = False
    in_double = False
    for idx, ch in enumerate(line):
        if ch == "'" and not in_double:
            in_single = not in_single
        elif ch == '"' and not in_single:
            in_double = not in_double
        elif ch == "#" and not in_single and not in_double:
            if idx == 0 or line[idx - 1].isspace():
                return line[:idx]
    return line


def _parse_yaml_with_external(path: Path) -> tuple[bool, Any, str | None]:
    """Use PyYAML if installed, else Ruby Psych safe_load (no aliases), else stdlib validator."""
    try:
        import yaml  # type: ignore[import-not-found]

        data = yaml.safe_load(path.read_text(encoding="utf-8"))
        return True, data, None
    except ModuleNotFoundError:
        pass
    except Exception as exc:  # pragma: no cover - PyYAML error path
        return False, None, f"PyYAML parse error: {exc}"

    ruby_bin = shutil.which("ruby")
    if ruby_bin:
        ruby_script = (
            "require 'yaml'; require 'json'; "
            "doc = YAML.safe_load(File.read(ARGV[0]), aliases: false); "
            "puts JSON.generate(doc)"
        )
        proc = subprocess.run(
            [ruby_bin, "-e", ruby_script, str(path)],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
            shell=False,
        )
        if proc.returncode != 0:
            return False, None, f"Ruby YAML parse error: {proc.stderr.strip()}"
        return True, json.loads(proc.stdout), None

    return True, _parse_minimal_issue_yaml_stdlib(path.read_text(encoding="utf-8")), None


def _parse_minimal_issue_yaml_stdlib(text: str) -> dict[str, Any]:
    """Pure-stdlib fallback parser for simple GitHub Issue Form / config.yml structure."""
    data: dict[str, Any] = {}
    lines = text.splitlines()
    i = 0
    current_key: str | None = None
    in_labels = False
    labels: list[str] = []
    body_types: list[dict[str, Any]] = []
    cur_item: dict[str, Any] | None = None

    while i < len(lines):
        raw = lines[i]
        i += 1
        stripped_comment = _strip_yaml_comment(raw).rstrip()
        if not stripped_comment.strip():
            continue
        indent = len(stripped_comment) - len(stripped_comment.lstrip(" "))
        content = stripped_comment.strip()
        if indent == 0 and ":" in content:
            if cur_item is not None:
                body_types.append(cur_item)
                cur_item = None
            in_labels = False
            key, val = content.split(":", 1)
            current_key = key.strip()
            val = val.strip().strip('"').strip("'")
            if current_key == "blank_issues_enabled":
                data[current_key] = val.lower() == "true"
            elif current_key == "labels":
                if val.startswith("[") and val.endswith("]"):
                    labels.extend(x.strip().strip('"').strip("'") for x in val[1:-1].split(",") if x.strip())
                else:
                    in_labels = True
            elif current_key == "body":
                data["body"] = body_types
            elif val:
                data[current_key] = val
        elif in_labels and content.startswith("- "):
            labels.append(content[2:].strip().strip('"').strip("'"))
        elif current_key == "body":
            if indent == 2 and content.startswith("- type:"):
                if cur_item is not None:
                    body_types.append(cur_item)
                cur_item = {"type": content.split(":", 1)[1].strip(), "attributes": {}}
            elif cur_item is not None and content.startswith("id:"):
                cur_item["id"] = content.split(":", 1)[1].strip().strip('"').strip("'")
            elif cur_item is not None and content.startswith("label:"):
                cur_item["attributes"]["label"] = content.split(":", 1)[1].strip().strip('"').strip("'")
    if cur_item is not None:
        body_types.append(cur_item)
    if labels:
        data["labels"] = labels
    if body_types:
        data["body"] = body_types
    return data


def validate_templates(
    taxonomy: dict[str, Any],
    *,
    repos_root: Path = DEFAULT_REPOS_ROOT,
) -> dict[str, Any]:
    managed = set(managed_label_map(taxonomy))
    errors: list[str] = []
    checked_files: list[str] = []

    for repo in taxonomy["repositories"]:
        dir_name = repo["sibling_dir"]
        advisory_url = repo["security_advisory_url"]
        tpl_dir = repos_root / dir_name / ".github" / "ISSUE_TEMPLATE"
        if not tpl_dir.is_dir():
            errors.append(f"Missing ISSUE_TEMPLATE directory: {tpl_dir}")
            continue

        cfg_path = tpl_dir / "config.yml"
        if not cfg_path.is_file():
            errors.append(f"Missing config.yml: {cfg_path}")
        else:
            checked_files.append(str(cfg_path))
            cfg_text = cfg_path.read_text(encoding="utf-8")
            ok, cfg_doc, err = _parse_yaml_with_external(cfg_path)
            if not ok:
                errors.append(f"{cfg_path}: {err}")
            elif not isinstance(cfg_doc, dict):
                errors.append(f"{cfg_path}: expected YAML mapping")
            else:
                if cfg_doc.get("blank_issues_enabled") is not False:
                    errors.append(f"{cfg_path}: blank_issues_enabled must be false")
            if advisory_url not in cfg_text:
                errors.append(f"{cfg_path}: missing private security advisory URL {advisory_url}")

        for fname in EXPECTED_DEV_TEMPLATES.get(dir_name, ()):
            fpath = tpl_dir / fname
            if not fpath.is_file():
                errors.append(f"Missing expected dev template: {fpath}")
                continue
            checked_files.append(str(fpath))
            raw_text = fpath.read_text(encoding="utf-8")
            ok, doc, err = _parse_yaml_with_external(fpath)
            if not ok:
                errors.append(f"{fpath}: {err}")
                continue
            if not isinstance(doc, dict):
                errors.append(f"{fpath}: expected YAML mapping")
                continue
            for req in ("name", "description", "labels", "body"):
                if not doc.get(req):
                    errors.append(f"{fpath}: missing required key {req!r}")
            doc_labels = doc.get("labels", [])
            if not isinstance(doc_labels, list) or not doc_labels:
                errors.append(f"{fpath}: labels must be a non-empty list")
            else:
                unknown = sorted(set(str(x) for x in doc_labels) - managed)
                if unknown:
                    errors.append(f"{fpath}: unknown labels not in 33-label taxonomy: {unknown}")
                if "status:triage" not in doc_labels:
                    errors.append(f"{fpath}: default labels must include 'status:triage'")
            if advisory_url not in raw_text:
                errors.append(f"{fpath}: missing private security advisory URL {advisory_url}")
            body_items = doc.get("body", [])
            if isinstance(body_items, list):
                for item in body_items:
                    if not isinstance(item, dict):
                        continue
                    itype = str(item.get("type", ""))
                    if itype in ("file", "upload"):
                        errors.append(f"{fpath}: forbidden field type {itype!r}")
                    attrs = item.get("attributes") if isinstance(item.get("attributes"), dict) else {}
                    lbl_text = str(attrs.get("label", "")).casefold()
                    if itype in ("input", "textarea"):
                        for fw in FORBIDDEN_TEMPLATE_INPUT_WORDS:
                            if fw in lbl_text:
                                errors.append(f"{fpath}: input label asks for sensitive field ({fw!r})")
            if re.search(r"blank_issues_enabled\s*:\s*true", raw_text, re.IGNORECASE):
                errors.append(f"{fpath}: forbidden blank_issues_enabled: true")

        for fname in PRESERVED_EXISTING_TEMPLATES.get(dir_name, ()):
            fpath = tpl_dir / fname
            if not fpath.is_file():
                errors.append(f"Preserved template missing: {fpath}")
                continue
            checked_files.append(str(fpath))
            ok, doc, err = _parse_yaml_with_external(fpath)
            if not ok or not isinstance(doc, dict):
                errors.append(f"{fpath}: preserved template invalid YAML ({err})")

    return {"ok": len(errors) == 0, "checked_files": checked_files, "errors": errors}


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Race to Zero autonomous dev issue management CLI")
    parser.add_argument("--taxonomy", type=Path, default=DEFAULT_TAXONOMY_PATH)
    sub = parser.add_subparsers(dest="command", required=True)

    p_sync = sub.add_parser("sync-labels", help="Ensure the 33 managed taxonomy labels exist across repos")
    p_sync.add_argument("--repo", action="append", dest="repos")
    p_sync.add_argument("--apply", action="store_true")

    p_seed = sub.add_parser("seed-issues", help="Seed canonical dev issues with strict deduplication")
    p_seed.add_argument("--repo", action="append", dest="repos")
    p_seed.add_argument("--apply", action="store_true")

    p_rec = sub.add_parser("reconcile", help="Reconcile dev issues, PRs, and failed runs into dashboard artifacts")
    p_rec.add_argument("--repo", action="append", dest="repos")
    p_rec.add_argument("--offline-fixture", type=Path, default=None)
    p_rec.add_argument("--out-json", type=Path, default=DEFAULT_DASHBOARD_JSON)
    p_rec.add_argument("--out-md", type=Path, default=DEFAULT_DASHBOARD_MD)
    p_rec.add_argument("--now", type=str, default=None)

    p_val = sub.add_parser("validate-templates", help="Validate YAML issue forms across all 3 sibling repos")
    p_val.add_argument("--repos-root", type=Path, default=DEFAULT_REPOS_ROOT)
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    taxonomy = load_taxonomy(args.taxonomy)

    if args.command == "sync-labels":
        report = sync_labels(taxonomy, repos=args.repos, apply=args.apply)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    if args.command == "seed-issues":
        report = seed_issues(taxonomy, repos=args.repos, apply=args.apply)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    if args.command == "reconcile":
        ref_now = _parse_iso_utc(args.now) if args.now else datetime.now(timezone.utc)
        if args.offline_fixture is not None:
            fixture = json.loads(args.offline_fixture.read_text(encoding="utf-8"))
            repo_states = fixture["repos"]
            if args.repos:
                repo_states = {k: v for k, v in repo_states.items() if k in set(args.repos)}
            if ref_now is None or (args.now is None and fixture.get("generated_at")):
                parsed_gen = _parse_iso_utc(fixture.get("generated_at"))
                if parsed_gen is not None:
                    ref_now = parsed_gen
        else:
            target_repos = args.repos or [r["slug"] for r in taxonomy["repositories"]]
            repo_states = {slug: _fetch_repo_live_state(slug, run_gh_json) for slug in target_repos}

        dashboard = reconcile_state(taxonomy, repo_states, now=ref_now)
        md = render_dashboard_markdown(dashboard)
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(dashboard, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        args.out_md.write_text(md, encoding="utf-8")
        print(json.dumps(dashboard["totals"], indent=2, sort_keys=True))
        return 0

    if args.command == "validate-templates":
        report = validate_templates(taxonomy, repos_root=args.repos_root)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["ok"] else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
