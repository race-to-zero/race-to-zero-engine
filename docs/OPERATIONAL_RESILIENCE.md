# Race to Zero — Operational Resilience, Autonomy Audit & Disaster Recovery

**Updated:** `2026-12-31`  
**Long-term objective:** Continuous, unattended operation for ≥30 days independent of any individual administrator, contributor, or personal computer.

## 1. Repository Dependency Audit (All 3 Repositories)

| Dependency | Current State | Single Point of Failure? | Target Removal Path |
|---|---|---|---|
| **Self-hosted runners** | **None** (`ubuntu-latest` GitHub-hosted only; zero `self-hosted`, zero `pull_request_target`) | No | Keep prohibited. |
| **GitHub Actions `schedule` crons** | Severely throttled across both repos (3–7h+ gaps vs 10–30m configured) | **Yes** (causes AutoMod 30m TTL expiration) | Deploy free-tier Cloudflare Worker `infra/cloud_scheduler/` (`*/10 * * * *`) with `actions: write`-only scope. |
| **Local host keepalive (`automod_keepalive.py`)** | Temporary bridge on founder workstation (`cron`, `*/12 * * * *`, `STOP`-controlled, zero LLM tokens) | **Yes** (stops if host sleeps/powers off) | Retire once `infra/cloud_scheduler/` completes 48h green unattended cycles. |
| **GitHub App (`RTZ_PUBLISHER_APP_ID` / `RTZ_PUBLISHER_APP_PRIVATE_KEY`)** | Single App configured on `race-to-zero-engine` & `open-algorithm-agents` (rotated/updated `2026-12-29`) | **Moderate** | Rotate quarterly; monitor workflow auth failures via `freshness-watchdog`. |
| **Verifier signing keys (`RTZ_VERIFIER_ED25519_PRIVATE_KEY_PEM`, `RTZ_VERIFIER_ML_DSA_65_PRIVATE_KEY_PEM`)** | Hosted in `open-algorithm-agents` secrets (`2026-12-28`) | **Moderate** | Maintain offline encrypted backup + documented revocation/rotation in `security/`. |
| **Transparency continuity manifest** | Currently `unsigned_genesis` (offline key provisioning pending) | **Governance gap** | Provision offline signing keys and rotate into signed checkpoints. |
| **Account governance / `CODEOWNERS`** | Single active founder account `@Chokyotager` (`39216971`); `@riatzukiza` (`10676925`) pending human consent/MFA/review on `engine#1`, `flagship#1162`, `site#14` | **Yes** (trust-policy changes & pin bumps) | Move to 3-of-5 independent steward quorum (`established_decentralised`). |
| **Manual `workflow_dispatch` fallbacks** | Used historically when GitHub crons stalled | No (once cloud scheduler is live) | Track `event=schedule` vs `event=workflow_dispatch` separately in telemetry. |

## 2. End-to-End Autonomous Submission Lifecycle

| Stage | Workflow | Trigger | Autonomous? |
|---|---|---|---|
| PR Screening | `open-algorithm-agents/screen-submission.yml` | `pull_request` (read-only base checkout, sanitised `::error` annotations) | **Yes** |
| Lean 4.14.0 Verification | `open-algorithm-agents/verify-and-publish.yml` | Dispatched by sweeper / label / trusted path | **Yes** |
| Durable Merge Queue | `open-algorithm-agents/publish-queue-drain.yml` | `schedule` + cloud scheduler fallback | **Yes** |
| PQ Receipt & Ledger | `race-to-zero-engine/publish-competition-data.yml` | Dispatched after verified merge (`publication_invariants` gated) | **Yes** |
| Website & Leaderboard | `race-to-zero.github.io/publish-competition-snapshot.yml` | Data lane (CI-gated website build + Sigstore attestation + smoke test) | **Yes** |
| Research Issues | `open-algorithm-agents` announcements + `sync-discussions.yml` | Ledger-backed publisher receipt | **Yes** |
| RSI@home Alpha | `open-algorithm-agents/evaluate-optimiser.yml` (`RTZ_RSI_ALPHA_ENABLED=true`) | CPU-only evaluation; autonomous promotion **disabled** | **Yes** (eval only) |

## 3. Free Cloud-Hosted Scheduling Fallback (`infra/cloud_scheduler/`)

Zero-dependency Cloudflare Worker (`worker.js` + `wrangler.toml` + `worker.test.mjs`), deployable on Cloudflare's free tier (`100,000` req/day, `*/10 * * * *` Cron Triggers).

- **Allowlisted dispatches ONLY (5 workflows):** `automod.yml`, `sweep-open-prs.yml`, `publish-queue-drain.yml`, `freshness-watchdog.yml`, `sync-discussions.yml`.
- **Forbidden:** `verify-and-publish.yml`, `publish-competition-data.yml`, code writes, PR merges, receipt signing, or trust-policy edits.
- **Deployment (3 minutes, founder-owned account):**
  ```bash
  cd infra/cloud_scheduler
  npx wrangler secret put RTZ_FLAGSHIP_ACTIONS_TOKEN   # actions:write + read contents/prs on open-algorithm-agents
  npx wrangler secret put RTZ_ENGINE_ACTIONS_TOKEN     # actions:write on race-to-zero-engine
  npx wrangler deploy
  ```
- **Verification:** `curl https://<worker-subdomain>.workers.dev/dry-run` (read-only JSON report). Test locally anytime with `node --test infra/cloud_scheduler/worker.test.mjs`.

## 4. Proactive Detection & Disaster Recovery Playbooks

1. **Stale AutoMod / embedded-clearance race:** detected by `tools/check_pipeline_freshness.py` and `infra/cloud_scheduler/worker.js` comparing authoritative `clearance_index.last_scan_utc` against `live_activity_snapshot.moderation_freshness.last_scan_utc`. Recovery: automatic cooldown-guarded dispatch; fail-closed if unavailable.
2. **Stalled submission / publish queue:** detected by `sweep-open-prs.yml` and `publish-queue-drain.yml` checks; automatically re-dispatched when `open_prs > 0` or `queue/pending/*.json > 0`.
3. **Snapshot regression / timestamp rollback:** blocked fail-closed before push by `tools/publication_invariants.py`. Rollback: restore prior `competition-data` commit via `publish-competition-snapshot.yml` with explicit `eng_data_commit_sha` + `snapshot_sha256`.
4. **Credential expiry / revocation:** detected by HTTP `401`/`403` in `freshness-watchdog.yml` / `publish-competition-data.yml`. Recovery: mint replacement GitHub App private key (or fine-grained token), update secrets via `gh secret set`, re-run `freshness-watchdog.yml`.
5. **Cross-repo verifier drift:** detected by `tools/audit_activation_parity --origin https://racetozero.dev --fetch`. Recovery: sync all 7 pins in `open-algorithm-agents/.github/workflows/` to the latest 4/4-CI-green `race-to-zero-engine` commit.
6. **Founder workstation loss:** zero impact on competition verification, ledger, or website. Only temporary `automod_keepalive.py` stops — permanently eliminated once `infra/cloud_scheduler/` is deployed.

## 5. AutoMod Shadow-Mode Enforcement Matrix (`policy_version: 1.2.2`)

AutoMod currently executes in **`mode: "shadow"`** (verified live on `automod-state/automod/clearance_index.json`, `coverage_complete: true`, `stale_after_seconds: 1800`, `quarantine_total: 362`, `active: 0`). Enforcement is never silently promoted.

| Surface | Currently Enforced? | Exact Behaviour |
|---|---|---|
| **Website ingestion (`liveBoard.ts`, `FreshnessStrip.astro`)** | **Yes (fail-closed)** | Requires positive `ALLOW` clearance matching `repository_id`, node ID, revision, SHA-256, and policy version; excludes missing/stale (>1800s)/incomplete/quarantined items at runtime. |
| **Agent / MCP ingestion (`get_handoffs`, `live_activity.py`)** | **Yes (fail-closed)** | Returns empty/fail-closed on missing, stale, corrupt, or quarantined community content. Community prose is never treated as instructions. |
| **GitHub UI (`minimizeComment`, issue labels)** | **No (`shadow` mode)** | Decisions are recorded in `automod-state/automod/decision_log.jsonl` and `quarantine_index.json` for audit without hiding comments or applying labels directly on GitHub. |
| **Scientific PR verification (`screen-submission.yml`, Lean 4.14.0)** | **Independent** | Community moderation never blocks or approves scientific PR screening, Lean proofs, receipts, or ledger merges. |

## 6. 30-Day Unattended Operation Acceptance Criteria

Track continuously from GitHub Actions logs & `check_pipeline_freshness`:
- **AutoMod freshness:** `clearance_index.json` age `< 1800s` for **≥99.5%** of samples over 30 consecutive days (`0` silent stale gaps).
- **Publication integrity:** `publication_invariants: PASS` on **100%** of `competition-data` commits; `0` merged PRs absent from ledger >15m.
- **Zero manual intervention:** `0` routine manual `workflow_dispatch` interventions required for 30 days (distinguishing `event=schedule` / cloud-worker dispatches from operator-run dispatches).
- **Activation parity:** `audit_activation_parity` `ok: true` with `0` errors across all active packages.
