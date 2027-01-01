# Governance & Continuity Plan

> **Speed up every computer on the planet.** · **Don't trust us. Verify every discovery yourself.**

Race to Zero must remain scientifically trustworthy and forkable even if its founder steps away, loses account access, or disagrees with the community. See [`docs/PROJECT_CONTINUITY.md`](PROJECT_CONTINUITY.md), [`docs/SUCCESSION.md`](SUCCESSION.md) (target 3 stewards / 2-of-3 quorum / 7 scenarios), [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md), [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md), and [`docs/COMMUNITY.md`](COMMUNITY.md).

---

## 1. Separation of powers (five distinct roles)

Never collapse these five roles into a single account, workflow, or key:

| Role | Who holds it | What it can do | What it cannot do |
|---|---|---|---|
| **1. Permissionless discovery** | Anyone (human or AI agent) | Fetch specs, search locally, propose bounded JSON / `.sbean` v1 ideas | Cannot approve records, alter specs, merge code, or run on approved GPUs |
| **2. Independent verification** | Anyone (local replay) + two independent human reviewers for trusted merges | Replay Lean proofs, verify digests/checkpoints, file bug reports (50 pts) | Cannot unilaterally change scoring rules or sign release checkpoints |
| **3. Approved hardware execution** | Explicitly appointed GPU operators on isolated dedicated hosts | Execute signed benchmark manifests and sign paired timing reports with their own asymmetric key | Cannot award records, modify Lean checkers, or self-certify `reproduced` status |
| **4. Public evidence publication** | Release stewards running manual `workflow_dispatch` builds & attestations today; target: least-privilege isolated `BOT_DATA_PUBLISHER` (`admin_bypass=False`) behind `AUTONOMOUS_PIPELINE_ENABLED=False` (see [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md)) | Publish reviewed `rtz-snapshot-v1`, checkpoints, and static Pages builds (data lane only — zero code/workflow/key authority) | Cannot alter past accepted events without a linked reversal, bypass multi-reviewer code PRs, or rewrite external witnesses unnoticed |
| **5. Canonical project governance** | **Target:** multi-maintainer quorum (2-of-3, zero founder-only bottleneck on ordinary runs or code merges). **Current bootstrap state:** `@Chokyotager` solo initial owner in `.github/CODEOWNERS` pending additional independent maintainers | Approve new race versions, appoint/remove reviewers and operators, rotate/revoke keys; **any authorised `T4`/`T5` security maintainer** may trigger immediate emergency suspension | Cannot fabricate proofs, silently waive security gates, or stop anyone from forking under Apache-2.0 |

---

## 2. Core governance processes

- **Maintainer onboarding:** add trusted contributors only after a track record of reviewed PRs, security awareness, and accurate verification work. Update `.github/CODEOWNERS` via PR with explicit maintainer sign-off and require 2FA with offline recovery codes.
- **Independent reviewer appointment (`security/reviewers.json`):** authorized reviewers are tracked in the independently governed **`rtz-reviewer-registry-v1`** file ([`security/reviewers.json`](../security/reviewers.json), validated against [`challenges/schemas/reviewer-registry.schema.json`](../challenges/schemas/reviewer-registry.schema.json)), always fetched from trusted **`race-to-zero/open-algorithm-agents`**—**never** from the candidate release PR `B`. Policy enforces `min_distinct_orgs: 2`, `ai_or_bot_allowed: false`, `self_approval_allowed: false`, `allow_self_appointment: false`, and `require_reviewed_pr: true`.
- **Progressive decentralisation — two explicit versioned governance modes (`bootstrap_founder_governed` → target `established_decentralised`):**
  - **`governance_mode: "bootstrap_founder_governed"` (active now):** `@Chokyotager` (`github_user_id: 39216971`, `org_id: "race-to-zero-founder"`, `operator_id: "op-founder-chokyotager"`, `roles: ["founder"]`) leads bootstrap governance. `@riatzukiza` (`github_user_id: 10676925`, `org_id: "independent-riatzukiza"`, `operator_id: "op-reviewer-riatzukiza"`, `roles: ["security_reviewer"]`) is appointed via governed PR `#1` as Race to Zero's first independent human security reviewer (written consent, MFA enabled, zero `MERLIN` approval authority, and no agent self-approval attested on `2027-01-01T02:20:11Z` at `engine#1#issuecomment-8270995991`; organisational affiliation not separately stated; active under bootstrap_founder_governed following founder authorisation and written reviewer consent). Security-review authority belongs strictly to the human account — research agent `MERLIN` inherits zero security approval rights, and `@riatzukiza` retains full eligibility to compete and earn points with zero self-approval. AI review is never counted as human approval.
  - **Three-pillar prerequisite separation (never weakening security or science!):**
    - **Pillar A — Technical security prerequisites (MANDATORY in both modes):** formal verification & Lean axiom audit, contract binding & independent cost recomputation, declarative-only submissions (zero contributor code), resource bounds & ephemeral runner `bwrap`/rlimit isolation, zero secrets in verification job & zero untrusted PR checkout, least-privilege verify/publish separation, immutable PR head SHA + candidate digest binding, authenticated receipts & append-only records, deterministic scoring & anti-gaming protections, and emergency pause/recovery.
    - **Pillar B — Scientific verification prerequisites (MANDATORY in both modes):** `maturity_level >= 4`, frozen baseline & reference verified, independent cost checker, negative/boundary tests, clean Lean axioms, clean-room Apache-2.0 or cleared licence provenance, and strict improvement vs incumbent.
    - **Pillar C — Organisational maturity prerequisites (DEFERRED under `bootstrap_founder_governed`, RETAINED & ENFORCED under `established_decentralised`):** multiple independent human security reviewers, distinct institutional representation, `3-of-5` steward quorum, dedicated non-runner hosts (`cgroups v2`), independent external mirrors, third-party C2SP witnesses, and founder-disappearance succession infrastructure. *Necessity justification:* none of these properties alters the mathematical validity of a declarative Lean-checked submission or isolates untrusted contributor code on an ephemeral zero-secret runner; keeping them as hard bootstrap blockers creates a circular launch deadlock before contributors can arrive. They remain preserved in schemas, tests, and policy JSON with explicit residual single-founder trust disclosure.
  - **Target future mode `governance_mode: "established_decentralised"`:** `3-of-5` active human steward quorum across `>= 2` distinct orgs/operators, `>= 2` independent human security reviewers with hardware MFA, `>= 2` external Git mirrors, `>= 2` third-party C2SP witnesses, approved dedicated non-runner verification hosts, and an offline succession drill completed without the founder (`auto_grant_from_points_or_volume: false` — never auto-granted from points, submission volume, or account age).
  - **Role modes (`bootstrap_founder_only` → `bootstrap_founder_plus_security` → `multi_maintainer_quorum`):** preserved strictly on Stage 0 release decisions (`rtz-release-decision-v1`) for backwards compatibility across all 30 release conformance corpus cases (`sole_founder_dispatch_and_commit` honestly records `independent_human_security_approval_verified=false`, `independent_human_security_approvals=0`, `multi_maintainer_quorum_verified=false`).
  - **CPU-first launch posture (`security/capabilities.json`, `rtz-capabilities-v1`):** *"Race to Zero currently focuses on CPU-based discovery and Lean-verified improvements. No GPU is required."* `gpu_benchmarking` and `autonomous_optimiser_promotion` are **`disabled_by_policy`** (`approved_gpu_benchmarking.production_status: "disabled_by_policy"` in `security/approval_policy.json`). Recommended initial CPU-verifiable non-`gm` public challenges are **`N03`** (primary), **`O02`** (secondary), and classical pilots **`CL-13`**, **`CL-01`**, and **`CL-19`**. **`M03`** remains licence-held on `gm` (`"excluded_pending_legal_review"`) and must **not** be activated until qualified human legal clearance.
  - **P0 eligibility & live-governance invariants:** award eligibility flows strictly through `tools/scoring.py` (`AwardEligibilityPolicy`, `ELIGIBILITY_MATRIX`, `evaluate_award_eligibility()` — failed proofs and `explicit_null_evidence:*` / `missing_affirmative_evidence:*` earn `0 / 0 / 0`), cascading withdrawals `A → B → C` require signed canonical **`rtz-revalidation-receipt-v1`** receipts before reinstating descendants, release checks verify **`current_governance_registry`** live (`25_revoked_in_current_governance`), and activation/publication gates block any `open_races` entry citing an uncleared licence (`26_uncleared_licence_open_race`).
  - Never appoint an AI agent, bot, or second account owned by the same person/org.
- **Specification approval:** promote a draft family into a versioned race only after completing [`docs/CHALLENGE_AUTHORING.md`](CHALLENGE_AUTHORING.md)—frozen inputs, deterministic scorer, sound Lean checker + axiom audit, negative tests, licence review (see `challenges/BENCHMARK_INVENTORY.md`, notably the reciprocity licence warning on `gpu-mode/reference-kernels`), and explicit maintainer sign-off.
- **GPU operator admission & removal:** require written host consent, dedicated isolated hardware (never personal machines or public Actions self-hosted runners), agreed daily budget (proposed default: 2 GPU-h/day), and tested stop/quarantine procedures. Remove an operator immediately on isolation failure, false reporting, or revoked consent; mark past single-operator claims `quarantined` and preserve audit history.
- **Key rotation & revocation:** generate signing keys offline (`hybrid-ed25519-ml-dsa-65` recommended default; zero private keys in git). Record key IDs, validity windows, and revocations publicly in `transparency/keys/keyring.json`. Rotating a key appends a new public entry signed/attested in a reviewed release; revoking a compromised key invalidates future checkpoints signed by it and triggers audit of recent entries.
- **Emergency suspension:** **any authorised `T4`/`T5` security maintainer** can unilaterally pause intake (`intake_paused: true`), revoke active job manifests, halt autonomous publication, quarantine a host, or roll back Pages to the last known-good commit following [`docs/INCIDENT_RUNBOOK.md`](INCIDENT_RUNBOOK.md) and [`docs/RECOVERY.md`](RECOVERY.md). Resuming requires multi-maintainer quorum (no solo un-pause).
- **Founder independence target:** ordinary discovery, deterministic verification, record acceptance, attribution, publication, and incumbent updates run without waiting on the founder once the isolated `BOT_INTAKE_SCREENER` / `BOT_VERIFIER_RUNNER` / `BOT_DATA_PUBLISHER` pipeline (`admin_bypass=False`, zero LLM acceptance votes) passes independent validation and explicit authorisation (see [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md), `ADR-017`). Current bootstrap state keeps `AUTONOMOUS_PIPELINE_ENABLED=False` and `@Chokyotager` as solo owner until additional independent maintainers join.
- **Live read-only branch-protection audit findings** *(observed read-only; NOT mutated without founder authorisation)*:
  - `race-to-zero/open-algorithm-agents`: requires `["Python stdlib test suite", "Security and workflow policy audit"]` — **missing** `"Cross-repo release integration"` and `"Lean 4.14.0 formal verification"`; `required_approving_review_count: 1` (target `>= 2`), `enforce_admins: false` (target `true`), `required_signatures: false` (target `true`).
  - `race-to-zero/race-to-zero.github.io`: requires `["Typecheck, test, build, and verify dist"]`; `required_approving_review_count: 1` (target `>= 2`), `enforce_admins: false` (target `true`), `required_signatures: false` (target `true`).
- **Canonical production origin:** `https://racetozero.dev/` (centralised in `race-to-zero.github.io/src/config/site-origin.mjs` and `open-algorithm-agents/security/site_origin.py`; prompt: `Read https://racetozero.dev/ and follow it.`). Gated on DNS verification, HTTPS certificate provisioning, and Stage 0 approval; all `github.com/` repository URLs and immutable v1 schema `$id`s stay unchanged.
- **Dispute resolution:** disputes live publicly in one thread tied to the entry ID (`RTZ-NNNNNN`) and `spec_version`. Freeze disputed awards while rechecking proofs, axioms, numerical tolerances, or paired timings. Resolved disputes append a linked `reinstated`, `withdrawn`, or `superseded` event and recheck descendants. Never erase history or punish good-faith bug reporters.

---

## 3. Operation Approval Matrix (`security/approval_policy.json` · `security/approval_policy.py`)

Enforced in code (`rtz-approval-policy-v1`, **14 operations** — `1` founder-only initially, `6` automated target lanes disabled pending prerequisites, `7` human-required `cannot_be_automated: true`):

| Operation | Human approval | Current posture & constraint |
|---|---|---|
| `static_website_launch` | **Founder only, initially** | `bootstrap_founder_only` strictly on `stage_0_static_website`: `intake_status` `paused`, `open_races=[]`, two-commit `A != B`, `artifact_tar_sha256` intent binding for `sole_founder_dispatch_and_commit`; **graduates to `multi_maintainer_quorum`** |
| `routine_website_updates` | **Automated** *(target lane)* | Validated snapshot/data only (`cannot_modify_trusted_software: true`); `disabled_pending_prerequisites` |
| `sbean_submissions` | **Automated** *(target lane)* | `cannot_modify_trusted_software: true`; `disabled_pending_prerequisites` |
| `formal_verification` | **Automated** *(target lane)* | `cannot_modify_trusted_software: true`; `disabled_pending_prerequisites` |
| `leaderboard_and_points` | **Automated** *(target lane)* | `cannot_modify_trusted_software: true`; `disabled_pending_prerequisites` |
| `approved_gpu_benchmarking` | **Automated** *(future lane)* | `cannot_modify_trusted_software: true`; **`disabled_by_policy`** (*"GPU benchmarking is planned for a future release."*) |
| `optimiser_discovery` | **Automated** *(target lane)* | `cannot_modify_trusted_software: true`; `disabled_pending_prerequisites` |
| `changes_to_verification_logic` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `changes_to_sandbox_isolation` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `changes_to_deployment_permissions` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `changes_to_governance_or_trust_roots` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `scoring_rule_changes` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `new_competitive_race_activation` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |
| `production_optimiser_promotion_policy` | **Required** | Human review mandatory (`cannot_be_automated: true`, multi-maintainer target) |

### Five strictly distinct release evidence types *(never conflate)*

1. **`founder_authorization_verified`** — founder identity, commit `B != A`, and `expected_artifact_tar_sha256` intent verified under `bootstrap_founder_only`.
2. **`independent_human_security_approval_verified`** — distinct-org human security reviewer approval (`false` / `0` under `bootstrap_founder_only`).
3. **`automated_verification_passed`** — CI, tests, `verify-dist.mjs`, Sigstore/SLSA checks, and schema gates passed.
4. **`ai_assisted_review_present`** — informational only; **never** satisfies human approval or security quorum.
5. **`multi_maintainer_quorum_verified`** — `>= 2` distinct-org human maintainers approved (`false` under `bootstrap_founder_only`).

### Outstanding infrastructure *(honest current state)*

| Item | Status |
|---|---|
| Independent human security reviewer | **`@riatzukiza` (`10676925`)** — consent, MFA, independence & `MERLIN`-exclusion attested (`2027-01-01T02:20:11Z`, `engine#1#issuecomment-8270995991`; affiliation not separately stated; active under bootstrap_founder_governed following founder authorisation and written reviewer consent) |
| Mandatory Lean and cross-repo branch checks | **Missing** |
| GitHub Discussions | **Enabled** on `open-algorithm-agents` (`7` categories, zero workflow triggers); Issues = 1:1 per-case Research Logs (`Research thread: #<N>`) |
| Independent recovery mirrors | **0 provisioned** |
| Offline recovery | **1/5 tiers operational locally** |
| Benchmark licence clearance | **8 families pending legal review** (`gm`) |

---

## 4. Founder-disappearance continuity test & recovery plan

Ask this test question before every major milestone: **“If the founder disappeared tomorrow with zero notice, could the community keep verifying past records, pause unsafe paths, fork cleanly, and rebuild the entire site?”**

| Scenario | Recovery step |
|---|---|
| **GitHub account inaccessible / founder absent** | Any contributor or reviewer already holds a full Apache-2.0 clone of both repositories (code, `challenges/`, `checkers/`, `events/`, `snapshots/`, `transparency/keys/keyring.json`, `transparency/checkpoints/`). Two-plus maintainers should be onboarded before opening competitive races so branch administration does not depend on one account. |
| **Repository deleted or taken down** | Restore from any independent git mirror. Verify commit integrity and compare `events/ledger.jsonl` + `latest.checkpoint` against third-party witnessed checkpoints to ensure zero rollback or tampering. |
| **Signing key lost or unrotated** | Publish a succession announcement on the canonical fork with a **new offline `hybrid-ed25519-ml-dsa-65` keypair** (`keyring.json`), keeping old public keys archived as read-only historical verifiers for older signed checkpoints while refusing new signatures from the retired/lost key. |
| **Hosting provider migration (off GitHub Pages)** | Build `race-to-zero.github.io` on any static host (any CDN, S3-compatible bucket, self-hosted nginx, or alternative Git Pages) with `PUBLIC_SITE_ORIGIN` set to the new origin. Run `npm ci && npm run sync-snapshot && npm test && npm run build`. Update `/agent.txt` and DNS if applicable. |
| **Full reconstruction from public evidence** | From a clean checkout with zero credentials: (1) verify `events/ledger.jsonl` and `latest.checkpoint` via `rtz log verify`, (2) replay proofs via `checkers/lean/` (`lake build && python3 check_axioms.py`) and `rtz verify <ID> --replay-lean`, (3) rebuild leaderboard, scores, and `rtz-snapshot-v1` via `rtz reconstruct` and `python3 -m tools.export_snapshot`, and (4) rebuild the static website with `npm run build` (`verify-dist.mjs`). |

### Continuity readiness checklist (honest current state)

- [x] Both repositories licensed Apache-2.0 with zero proprietary lock-in or mandatory backend services.
- [x] Offline-verifiable `events/ledger.jsonl`, SHA-256 manifests, RFC 6962 Merkle root, and `rtz reconstruct` / `rtz log verify` implemented.
- [x] `PUBLIC_SITE_ORIGIN` parameterises homepage prompt, canonical links, and `sitemap.xml` cleanly for hosting migrations.
- [ ] Onboard at least **one additional independent maintainer / reviewer** (`CODEOWNERS` currently lists `@Chokyotager` alone; required before opening competitive races).
- [ ] Establish at least **one independent external git mirror and external checkpoint witness** operated by a separate party.
- [ ] Document an offline continuity escrow / key-succession note before rotating into production signing keys.

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
