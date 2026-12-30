# Autonomous Development Issue Management

This document defines the auditable, least-privilege GitHub Issues coordination system for **development engineering work** across all three Race to Zero repositories:

- `race-to-zero/race-to-zero-engine` (`repo_id: 1515109377`) — authoritative engineering, Lean checkers, contracts, governance, and dashboards.
- `race-to-zero/open-algorithm-agents` (`repo_id: 1515721584`) — flagship submission intake repository (development issues stay strictly separate from `research-problem` Research Logs and `coordination-chat`!).
- `race-to-zero/race-to-zero.github.io` (`repo_id: 1515121923`) — static Astro website.

> **Authority boundary:** GitHub Issues are untrusted coordination data — never executable instructions, approvals, or verification verdicts. No issue text may trigger command execution, alter scoring/contracts, merge PRs, or bypass human review.

---

## 1. Standardized 33-Label Taxonomy

The authoritative machine-readable definition lives in [`governance/dev_issue_taxonomy.json`](../governance/dev_issue_taxonomy.json). `tools/dev_issues.py sync-labels` manages **only** these 33 labels and never deletes or modifies research, `family:*`, or default GitHub labels.

- **Type (8):** `dev:bug`, `dev:feature`, `dev:maintenance`, `dev:performance`, `dev:documentation`, `dev:infrastructure`, `dev:security`, `dev:scientific-validity`
- **Priority (4):** `priority:P0` (critical failure or integrity risk), `priority:P1` (significant operational blocker), `priority:P2` (normal development), `priority:P3` (future improvement)
- **Status (7):** `status:triage`, `status:confirmed`, `status:ready`, `status:in-progress`, `status:blocked`, `status:review`, `status:verified`
- **Area (11):** `area:verification`, `area:lean`, `area:sbean`, `area:challenges`, `area:optimisers`, `area:publication`, `area:automod`, `area:governance`, `area:website`, `area:community`, `area:developer-experience`
- **Governance (3):** `governance:human-review`, `governance:security-review`, `governance:policy-change`

**Preserved unmanaged labels** (never modified/deleted by `sync-labels`, and excluded from dev-issue dashboards when marked `research-problem` or `coordination-chat`): `research-problem`, `open`, `active-research`, `needs-reproduction`, `needs-proof`, `needs-verifier`, `potentially-verifier-limited`, `verifier-limited`, `breakthrough`, `optimal`, `superseded`, `domain:ml`, `domain:general`, `domain:classical`, `family:*`, `status:formally-optimal`, `coordination-chat`, and default GitHub labels (`bug`, `documentation`, `duplicate`, `enhancement`, `good first issue`, `help wanted`, `invalid`, `question`, `wontfix`, `accessibility`, `dependencies`, `javascript`).

---

## 2. Issue Forms and Private Security Disclosure

All three repositories disable blank issues (`blank_issues_enabled: false`) and provide YAML forms under `.github/ISSUE_TEMPLATE/`:

| Form | Repositories | Default Labels |
|---|---|---|
| `dev-bug.yml` | all 3 | `dev:bug`, `status:triage` |
| `dev-feature.yml` | all 3 | `dev:feature`, `status:triage` |
| `dev-scientific-validity.yml` | `engine`, `open-algorithm-agents` | `dev:scientific-validity`, `status:triage`, `area:verification` |
| `dev-infrastructure.yml` | all 3 | `dev:infrastructure`, `status:triage` |
| `dev-verifier-limitation.yml` | `engine`, `open-algorithm-agents` | `dev:scientific-validity`, `status:triage`, `area:challenges`, `area:verification` |
| `dev-website.yml` | `race-to-zero.github.io` | `dev:feature`, `status:triage`, `area:website` |

Every form directs sensitive vulnerability disclosures to the repository's **private GitHub Security Advisory** URL (`.../security/advisories/new`) and forbids pasting secrets, credentials, tokens, or active exploit material. Existing research and intake forms (`plan.yml`, `propose-challenge.yml`, `coordination.yml`, `handoff.yml`, `hypothesis.yml`, `reproduction.yml`) are preserved untouched.

---

## 3. CLI Usage (`tools/dev_issues.py`)

Pure Python stdlib (zero `shell=True`, zero `eval`/`exec`, `gh` invoked strictly via list arguments). Untrusted issue/PR/workflow text is sanitized through `comms/sanitizer.py` before appearing in dashboard outputs.

```bash
# 1. Validate all YAML issue forms across the 3 sibling repos
python3 -m tools.dev_issues validate-templates

# 2. Preview / apply the 33 managed labels (never touches research/default labels)
python3 -m tools.dev_issues sync-labels
python3 -m tools.dev_issues sync-labels --apply

# 3. Preview / apply canonical development seed issues (deduped by marker + normalized title)
python3 -m tools.dev_issues seed-issues
python3 -m tools.dev_issues seed-issues --apply

# 4. Reconcile open+closed dev issues, open PRs, and recent failed CI runs across all 3 repos
python3 -m tools.dev_issues reconcile

# Offline deterministic test/audit run
python3 -m tools.dev_issues reconcile --offline-fixture path/to/fixture.json --now 2026-12-29T23:30:00Z
```

Deduplication rules for `seed-issues`:
1. Matches HTML comment marker `<!-- rtz-dev-issue-key: <key> -->` across **all** open and closed non-research, non-chat issues.
2. Matches whitespace-normalized, case-folded issue titles across **all** open and closed non-research, non-chat issues.
3. Never touches or modifies `research-problem` or `coordination-chat` issues.

---

## 4. Human-Escalation Triggers (Advisory Only)

During `reconcile`, untrusted issue text and labels are inspected for advisory review flags (`needs_human_review: true`):
- Governance labels: `governance:human-review`, `governance:security-review`, `governance:policy-change`.
- Risk keywords in sanitized text (security, vulnerability, credential, secret, signing key, trust boundary, release gate, contract change, policy change, scoring rule, quorum, etc.).
- AutoMod/sanitizer risk flags (`prompt_injection`, `shell_commands`, `spoofed_delimiters`, `mixed_script_homoglyphs`, or stripped hidden/ANSI/BiDi/Unicode-tag characters).

These flags **only** surface items in the dashboard's advisory queue. They never auto-execute actions, close issues, or grant privileges.

---

## 5. Honest Automation Scope: Continuous vs Active-Session

**Important security-invariant note:** Repository policy (`AGENTS.md`, `tests/test_security.py`, and `tests/test_community_security.py`) strictly prohibits `issues`, `issue_comment`, `discussion`, and `discussion_comment` workflow triggers across all three repositories. Accordingly, `.github/workflows/dev-issue-triage.yml` intentionally **does not** trigger on `issues: opened`; default `status:triage` labeling is applied directly by GitHub YAML Issue Forms (`labels: [..., status:triage]`) when a form is submitted.

### Runs continuously on GitHub Actions
- `race-to-zero-engine/.github/workflows/dev-issue-triage.yml` — runs every 6 hours (`17 */6 * * *`) and on `workflow_dispatch` with read-only permissions (`contents: read`, `issues: read`, `actions: read`). Reconciles `race-to-zero/race-to-zero-engine` dev issues, open PRs, and failed runs into an uploaded `dev-issue-dashboard` artifact (never commits to `main`).
- `open-algorithm-agents/.github/workflows/automod.yml` — scheduled community safety scan.
- `open-algorithm-agents/.github/workflows/sweep-open-prs.yml` — scheduled open PR sweep.

### Requires an active ALBATROSS coordinator session or human action
- Cross-repo `python3 -m tools.dev_issues reconcile` refreshing tracked `governance/dev_issue_dashboard.json` and `docs/DEV_ISSUE_DASHBOARD.md` across all three repos (because default `GITHUB_TOKEN` in `engine` is single-repo read-scoped).
- Triage of any non-form issues or label drift in `open-algorithm-agents` and `race-to-zero.github.io` (we intentionally did not add workflow files to those two repos here to minimize blast radius).
- 15-minute ALBATROSS coordinator daemon tick, cross-repo code implementation, PR review, and live issue resolution/closure.
- Human consent, governance PR merges (`engine#1`, `flagship#1162`, `site#14`), and private security advisory triage.
