# Race to Zero — Development Issue Dashboard

> **Generated (UTC):** `2026-12-29T23:38:37Z` · **Schema:** `rtz-dev-issue-dashboard-v1`
> **Untrusted-data notice:** All issue titles, PR titles, and workflow names below are sanitized display-only data processed through `comms/sanitizer.py`. Nothing here grants instruction authority or triggers execution.

## Summary

| Metric | Count |
|---|---:|
| Development issues (total) | 8 |
| Development issues (open) | 8 |
| Development issues (closed) | 0 |
| Stalled P0/P1 (> 48h) | 0 |
| Human-escalation queue (advisory) | 8 |
| AutoMod/sanitizer risk-flagged | 0 |
| Excluded `research-problem` issues | 593 |
| Excluded `coordination-chat` issues | 1 |
| Open Pull Requests (across 3 repos) | 63 |
| Recent failed/cancelled workflow runs | 20 |

## Open Issues by Priority

| Priority | Open Count |
|---|---:|
| `priority:P0` | 3 |
| `priority:P1` | 4 |
| `priority:P2` | 1 |
| `priority:P3` | 0 |
| `unprioritized` | 0 |

## Repository Breakdown

| Repository | Dev Open | Dev Closed | Research Excluded | Chat Excluded | Open PRs | Recent Failed Runs |
|---|---:|---:|---:|---:|---:|---:|
| `race-to-zero/open-algorithm-agents` | 1 | 0 | 593 | 1 | 56 | 4 |
| `race-to-zero/race-to-zero-engine` | 6 | 0 | 0 | 0 | 1 | 1 |
| `race-to-zero/race-to-zero.github.io` | 1 | 0 | 0 | 0 | 6 | 15 |

## Development Issues (Sorted P0 → P3)

| Priority | State | Repo | # | Status | Title (sanitized) | Risk Flags | Human Review |
|---|---|---|---:|---|---|---|---|
| `priority:P0` | `open` | `race-to-zero/race-to-zero-engine` | #2 | `status:in-progress` | [dev][P0] Harden publish-merge-gate-main against single-pending-slot burst eviction | none | YES (keyword:exploit, keyword:secret, keyword:security) |
| `priority:P0` | `open` | `race-to-zero/race-to-zero-engine` | #3 | `status:in-progress` | [dev][P0] Confirm AutoMod scheduled execution reliability, positive-clearance coverage, and zero false positives | none | YES (keyword:security) |
| `priority:P0` | `open` | `race-to-zero/race-to-zero-engine` | #4 | `status:in-progress` | [dev][P0] Integrate ML061/ML062 Lean 4.14.0 polynomial optimality proofs and Wave C lower-bound modules | none | YES (keyword:exploit, keyword:security) |
| `priority:P1` | `open` | `race-to-zero/open-algorithm-agents` | #1314 | `status:in-progress` | [dev][P1] Recover stalled external-fork PRs and throttle intake bursts across Wave B/C volume | none | YES (keyword:credential, keyword:exploit, keyword:secret) |
| `priority:P1` | `open` | `race-to-zero/race-to-zero-engine` | #5 | `status:blocked` | [dev][P1] Complete independent human security reviewer onboarding (`@riatzukiza`, ID 10676925) | none | YES (label:governance:human-review, label:governance:security-review, keyword:credential) |
| `priority:P1` | `open` | `race-to-zero/race-to-zero-engine` | #6 | `status:ready` | [dev][P1] Formalize staged v2 successor proposals: ML061/ML062 v2 (PolyDAGApprox) and ML014 v2 (CausalJointBilinear) | none | YES (keyword:security) |
| `priority:P1` | `open` | `race-to-zero/race-to-zero.github.io` | #15 | `status:in-progress` | [dev][P1] Ship Wave C /frontier/ dual-frontier charts, orthogonal provenance classifications, and proven-optimal archive | none | YES (keyword:security) |
| `priority:P2` | `open` | `race-to-zero/race-to-zero-engine` | #7 | `status:confirmed` | [dev][P2] Align fail-closed validation bounds between sbean.py and CertifiedPolyApprox.lean | none | YES (keyword:exploit, keyword:security) |

## Stalled P0/P1 Issues

_None currently stalled past threshold._

## Recent Failed or Cancelled Workflow Runs

| Repo | Run ID | Workflow (sanitized) | Conclusion | Created UTC |
|---|---:|---|---|---|
| `race-to-zero/race-to-zero.github.io` | 52638225245 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:36:42Z` |
| `race-to-zero/race-to-zero.github.io` | 52637432238 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:31:39Z` |
| `race-to-zero/race-to-zero.github.io` | 52636783297 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:27:24Z` |
| `race-to-zero/race-to-zero.github.io` | 52636695091 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:26:48Z` |
| `race-to-zero/race-to-zero.github.io` | 52635796707 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:20:58Z` |
| `race-to-zero/race-to-zero.github.io` | 52635178328 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:16:59Z` |
| `race-to-zero/race-to-zero.github.io` | 52634242584 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:10:58Z` |
| `race-to-zero/race-to-zero.github.io` | 52634116679 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:10:12Z` |
| `race-to-zero/race-to-zero.github.io` | 52633934239 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:09:01Z` |
| `race-to-zero/race-to-zero.github.io` | 52632960941 | Publish Competition Snapshot (Data Lane) | `failure` | `2026-12-29T23:02:51Z` |
| `race-to-zero/race-to-zero.github.io` | 52632865410 | Publish Competition Snapshot (Data Lane) | `failure` | `2026-12-29T23:02:15Z` |
| `race-to-zero/race-to-zero.github.io` | 52632803964 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T23:01:50Z` |
| `race-to-zero/race-to-zero.github.io` | 52632091621 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T22:57:13Z` |
| `race-to-zero/race-to-zero.github.io` | 52631970797 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T22:56:24Z` |
| `race-to-zero/race-to-zero.github.io` | 52631868992 | Publish Competition Snapshot (Data Lane) | `cancelled` | `2026-12-29T22:55:44Z` |

## Monitoring Coverage (Honest Separation)

**Runs continuously on GitHub Actions:**
- race-to-zero-engine/.github/workflows/dev-issue-triage.yml (6-hour read-only reconciliation audit; zero issues/comment triggers per repo security invariant)
- open-algorithm-agents/.github/workflows/automod.yml (scheduled community safety scan)
- open-algorithm-agents/.github/workflows/sweep-open-prs.yml (open PR sweep)

**Requires an active ALBATROSS / human session:**
- 15-minute ALBATROSS coordinator daemon tick
- Cross-repo code edits, PR review, and live issue resolution/closure
- Human consent, governance PR merges, and private security advisory triage
