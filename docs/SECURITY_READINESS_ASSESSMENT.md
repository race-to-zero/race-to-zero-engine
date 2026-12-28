<!--
Copyright 2026 Race to Zero contributors
SPDX-License-Identifier: Apache-2.0
-->

# Race to Zero — Independent Security Readiness Assessment

- **Assessment date:** 2026-12-28 (UTC) — **Wave P0-3 Final Reconciled Re-Audit**
- **Assessor role:** Independent AI Security & Integrity Review (`@security`) — read-only assurance re-audit of Wave Z, Wave ZT, Wave P0-1, Wave P0-2, and P0-3 remediations (no self-approval; zero code modifications; zero git operations)
- **Audited repository revisions (explicit pre-commit state):**
  - `race-to-zero/open-algorithm-agents`: `main` HEAD `3fb3c71` (CI Run `52325378197` `success`) **+ uncommitted local Wave P0-1 / P0-3 remediation working tree** (`security/{instructions,release_gates,release_rehearsal}.py`, `challenges/schemas/{agent-instruction-manifest,release-decision}.schema.json`, `docs/{FEATURE_INVENTORY.json,SECURITY_RELEASE_GATES.md,SECURITY_READINESS_ASSESSMENT.md}`, `.github/workflows/ci.yml`, `tests/test_{registry,release_gates,release_rehearsal,sbom,zero_trust_controls}.py`)
  - `race-to-zero/race-to-zero.github.io`: `main` HEAD `1054d09` (CI Run `52325342080` `success`) **+ uncommitted local Wave P0-2 / P0-3 remediation working tree** (`.github/workflows/deploy.yml`, `scripts/verify-release-approval.mjs`, `tests/unit/release-approval.test.ts`)
- **Cross-references:**
  - Feature & module inventory: [`docs/FEATURE_INVENTORY.json`](FEATURE_INVENTORY.json)
  - Security invariants & assurance matrix: [`docs/SECURITY_INVARIANTS.md`](SECURITY_INVARIANTS.md), [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md)
  - Reconciled stage gates & rehearsal: [`docs/SECURITY_RELEASE_GATES.md`](SECURITY_RELEASE_GATES.md), `security/release_gates.py`, `security/release_rehearsal.py`
  - Schemas & deploy verification: `challenges/schemas/agent-instruction-manifest.schema.json`, `challenges/schemas/release-decision.schema.json`, `race-to-zero.github.io/scripts/verify-release-approval.mjs`, `race-to-zero.github.io/.github/workflows/deploy.yml`
- **Governance & AI-vs-Human boundary:**
  - **Independent AI review (COMPLETED):** `@security` and `@verifier` completed independent automated and manual AI technical review.
  - **Independent human security approval (`0` RECORDED TODAY):** **Independent AI review NEVER counts as independent human security approval.** Zero independent human security approvals and zero founder release approvals are recorded today.
  - **Expressiveness preservation:** Wave P0-1, P0-2, and P0-3 hardening changes touch ONLY release governance, manifest/decision schema alignment, CI checks, and deployment verification. `.sbean` algorithm expressiveness (positive 28-node AST allowlist, `M03` 80 -> 48 Lean-verified factoring) and Level 2 `.obean` optimiser search space remain **completely unconstrained**.

---

## 1. Executive Summary & Per-Stage Verdicts (Reconciled)

| Stage | Scope | Independent Verdict | Open Findings by ID (Reconciled with §4) | Human Approvals Recorded | Mandatory Blockers / Conditions |
|---|---|---|---|---|---|
| **`stage_0_static_website`** | Public static website (`race-to-zero.github.io`), N03 onboarding, `/join/` local validator, `/races/` 144 draft catalogue, `/agent.txt`, `/optimisers/`, `/verify/`, reviewed M03 `.sbean` downloads — **0 open races, `intake_paused: true`** | **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL** | **0 Critical** · **0 High on static website files** (**1 High governance gate:** `H-01`) · **2 Medium** (`M-03`, `M-07`) | **0 / 1** independent human security approval *(AI review does NOT count)* | 1. Commit & push reviewed P0-1/P0-2/P0-3 changes to `main` on both repos with green GitHub Actions CI (`0` unpinned Actions).<br>2. Resolve operational `artifact_tar_sha256` determinism/circularity (`M-07`) before opening the first real Stage 0 release PR.<br>3. Obtain genuine independent **human** security approval (`H-01`) and founder approval via authenticated GitHub PR review on the exact head commit, switch Pages source to **GitHub Actions**, manually dispatch `deploy.yml`, and verify live `/`, `/join.txt`, and `/join.sh` bytes. |
| **`stage_1_public_intake`** | Public submission intake via GitHub Issues (bounded JSON / `.sbean`) | **BLOCK** | **0 Critical** · **2 High** (`H-01`, `H-04`) · **1 Medium** (`M-07`) | **0 / 1** distinct independent human reviewer | Stage 0 prerequisites + `intake_paused=false` review + ≥ 1 independent human reviewer (`H-01`) + dedicated non-runner cgroups v2 verification host (`H-04`). |
| **`stage_2_competitive_race`** | First open competitive race awarding formal work records (`A01`, `M02`, or `M03`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-07`) | **0 / 2** distinct-org independent human reviewers | Stage 1 prerequisites + ≥ 2 distinct-org human reviewers (`H-01`), race at Maturity Level ≥ 4 with clean Lean axiom replay (`H-05`), signed transparency checkpoint & external witness (`H-03`), cgroups v2 container sandbox (`H-04`), and upstream `bean-lang` fix before any `cbean` race (`H-02`). |
| **`stage_3_gpu_benchmarking`** | Federated paired GPU benchmarking (`T1`–`T3`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-07`) | **0 / 2** distinct-org independent human reviewers | Stage 2 prerequisites + dedicated non-runner isolated GPU operator hosts (`DEFAULT_DISPATCH_ENABLED = False`, `H-04`), asymmetric operator keyring (`hmac-sha256` forbidden), calibration & emergency stop verification, and explicit operator GPU unlock. |
| **`stage_4_optimiser_promotion`** | Level 2 (`.obean` v1) optimiser research-archive promotion | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-07`) | **0 / 2** distinct-org independent human reviewers | Full Stage 2 maturity (`security/release_gates.py` enforces `_STAGE_2_CHECKS` + `research_archive_only`) + founder approval; autonomous production promotion is **permanently forbidden** (`autonomous_production_promotion_allowed === False`). |

> **Reconciliation summary:** Total open findings across Section 4 are **0 Critical, 5 High (`H-01`–`H-05`), 2 Medium (`M-03`, `M-07`), and 6 Low/Info (`L-01`–`L-06`)**. Six prior findings (**`M-01`**, **`M-02`**, **`M-04`**, **`M-05`**, **`M-06`**, and **`L-07`**) are verified **RESOLVED** (see §4.0).

---

## 2. Control Status Matrix

| Control Area | Implemented | Tested | Operational | Independently Approved (Human) |
|---|---|---|---|---|
| Static website hygiene (`verify-dist`, `join.txt`/`join.sh`, 0 `/practice/`, JSON `<` escaping, 500 KB gzip budget) | **Yes** (`scripts/verify-dist.mjs`, `src/`) | **Yes** (Playwright 18/18, Vitest 33/33, CI `52325342080`) | **No** (live Pages deploy held) | **No (0)** |
| Safe `.sbean` v1 positive AST allowlist, resource analyzer, 35 dynamic backward contracts & M03 v1 package | **Yes** (`checkers/bean/sbean.py`, `src/lib/sbean.ts`) | **Yes** (13-fixture corpus, Lean 4.14.0 + v4.36.0) | **Partial** (local/CI only; intake paused) | **No (0)** |
| Signed agent instruction manifest schema alignment (`rtz-agent-instruction-manifest-v1`, out-of-band keyring, no inline keys) | **Yes** (`security/instructions.py`, schema aligned; `M-01` resolved) | **Yes** (`tests/test_zero_trust_controls.py`, Ed25519 + hybrid ML-DSA-65) | **No** (no offline signing key ceremony yet) | **No (0)** |
| CI security suites + SBOM SHA-40 action pinning (23 pins: 7 eng + 16 site, 0 unpinned) | **Yes** (`.github/workflows/ci.yml` 19 suites; `M-02` & `M-04` resolved) | **Yes** (71/71 security suites OK; `tools.sbom --check` PASS) | **Partial** (active on `3fb3c71`; P0-1/P0-3 pending push) | **No (0)** |
| Mandatory fail-closed release gates, behavioural probes & review revocation (`security/release_gates.py`, Stages 0–4) | **Yes** (aligned with `release-decision.schema.json`; `M-05` & `M-06` resolved) | **Yes** (rehearsal 8/8 OK, `test_release_gates` + `test_release_rehearsal` OK) | **No** (0 human approvals; all 5 stages BLOCKED) | **No (0)** |
| Authenticated GitHub PR approval & `artifact.tar` Sigstore deploy gate (`verify-release-approval.mjs`, `deploy.yml`) | **Yes** (`workflow_dispatch`, env-passed, `tar` pre-audit, canonical schema, 3 Sigstore attestations, pre-deploy SHA check) | **Yes** (`tests/unit/release-approval.test.ts` 9/9 Vitest, `TestWorkflowSecurityAudit` 4/4) | **No** (`deploy.yml` held; operational `M-07` open) | **No (0)** |
| Transparency log, hybrid Ed25519+ML-DSA-65 signing & append-only recovery (`transparency/`) | **Yes** (`transparency/{cas,log,checkpoint,signing,recovery}.py`) | **Yes** (`tests/test_transparency.py`, `tests/test_recovery.py`) | **No** (unsigned genesis checkpoint; 0 external witnesses) | **No (0)** |
| Zero-trust roles, fairness caps, privacy sanitizer & agent comms bridge (`security/`, `comms/`) | **Yes** (`roles.py`, `fairness.py`, `privacy.py`, `comms/`) | **Yes** (71/71 security tests + behavioural probes) | **No** (intake paused; not wired to live service) | **No (0)** |
| Dedicated cgroups v2 network-free container sandbox for untrusted `.sbean` / Lean verification | **No** (`H-04`) | **No** | **No** | **No (0)** |
| Federated paired GPU benchmarking (`T0`–`T3`, isolated non-runner GPU hosts, asymmetric operator keyring) | **Partial** (protocol & 9 scenarios in `bench/`; `DEFAULT_DISPATCH_ENABLED = False`) | **Simulated** (CPU-only dev fixtures; 0 CUDA runs) | **No** (0 approved isolated GPU hosts or 2nd operator) | **No (0)** |
| Level 2 `.obean` optimiser discovery & anti-circular lineage (`optimisers/`, `research_archive_only`) | **Yes** (`autonomous_production_promotion_allowed = False`) | **Yes** (CPU-only tests; `pt_emc_probe` honestly unavailable) | **No** (Stage 4 blocked pending Stage 2 maturity) | **No (0)** |

---

## 3. Verification & Offline Rehearsal Results (Executed Read-Only)

### 3.1 Read-Only Verification Commands Executed After P0-3 Remediations
1. **Security & Integrity Unittest Suites (8 modules, 71 tests) — PASS:**
   ```bash
   /home/hilbert/miniconda3/envs/racetozero/bin/python3 -m unittest \
     tests/test_security.py tests/test_security_invariants.py \
     tests/test_release_gates.py tests/test_release_rehearsal.py \
     tests/test_zero_trust_controls.py tests/test_recovery.py \
     tests/test_sbom.py tests/test_feature_inventory.py -q
   ```
   Result: **`Ran 71 tests in 3.899s — OK`** (0 failures, 0 errors; `TestStaticSecretAndKeyScan.test_no_secrets_in_repositories` and new review-revocation / canonical-schema checks all green).
2. **8-Scenario Offline Rehearsal (`python3 -m security.release_rehearsal`):** **8 / 8 OK** (exit `0`) — see §3.2.
3. **Behavioural Live Gate Audit (`python3 -m security.release_gates --stage all --expect-blocked-stages stage_0_static_website,stage_1_public_intake,stage_2_competitive_race,stage_3_gpu_benchmarking,stage_4_optimiser_promotion`):** **PASS (exit `0`)** — confirmed all 5 stages remain `BLOCKED` fail-closed (`fixture_mode=production`, `open_races_count=0`, `intake_paused=True`, `GPU default dispatch disabled=True`, `autonomous_production_promotion_allowed=False`, `independent_human_security_approvals=0`).
4. **Supply-Chain & SBOM Check (`python3 -m tools.sbom --check --include-site`):** **`SBOM CHECK PASS`** — `lean=leanprover/lean4:v4.14.0 (bean_req=leanprover/lean4:v4.36.0), bean=0.5.3, cubeans=0.1.0a1, actions=7 eng pins + 16 site pins (0 unpinned), node=22.23.4, gpu=not_installed_or_disabled_cpu_pilot`.

### 3.2 Offline 8-Scenario Rehearsal Results (`SYNTHETIC REHEARSAL FIXTURE — NOT REAL APPROVAL`)

> **Disclaimer:** Every row below ran offline in `security/release_rehearsal.py` using synthetic GitHub PR/review JSON and a temporary synthetic `dist.tar`. **Zero real GitHub approvals or live deployments occurred.**

| # | Scenario ID | Expected | Actual | Result | What Was Verified |
|---|---|---|---|---|---|
| 1 | `1_valid_synthetic_stage0_rehearsal` | `PASS` | `PASS` | **OK** | Valid canonical `rtz-release-decision-v1`, matching real `snapshot.json` + synthetic `dist.tar` SHA-256s, fresh `rtz-test-evidence-v1`, distinct synthetic authorized human reviews |
| 2 | `2_missing_github_approval` | `BLOCKED` | `BLOCKED` | **OK** | Empty `github_reviews` fails closed (`no_valid_github_human_approvals`) |
| 3 | `3_stale_commit_and_expired_decision` | `BLOCKED` | `BLOCKED` | **OK** | Stale `commit_id` and past `expires_utc` rejected |
| 4 | `4_inconsistent_eng_sha_snapshot_and_tampered_tar` | `BLOCKED` | `BLOCKED` | **OK** | Mismatched `eng_repo_commit_sha`, altered `snapshot.json`, and 1-byte tampered `artifact.tar` all rejected |
| 5 | `5_self_approval_dispatcher_bot_ai_unauthorised` | `BLOCKED` | `BLOCKED` | **OK** | All 5 variants (`pr_author_self`, `dispatcher_self`, `bot_account`, `ai_agent_login`, `unauthorised_user`) rejected |
| 6 | `6_stale_or_failing_test_evidence` | `BLOCKED` | `BLOCKED` | **OK** | Failed check (`sbean_conformance_13_of_13=False`) and expired `test_evidence` rejected |
| 7 | `7_stage1_missing_cgroups_v2_isolation` | `BLOCKED` | `BLOCKED` | **OK** | Stage 1 fails closed without `dedicated_non_runner_host_cgroups_v2=True` |
| 8 | `8_stage4_missing_stage2_maturity_and_autonomous_promo_true` | `BLOCKED` | `BLOCKED` | **OK** | Stage 4 fails closed when Stage 2 maturity is missing and when `autonomous_production_promotion_allowed=True` |

### 3.3 Wave P0-2 / P0-3 Website Deploy Gate Audit (`race-to-zero.github.io`)
- **`deploy.yml` workflow hygiene:** Strictly `workflow_dispatch` only; zero inline `${{ }}` inside any `run:` block (all inputs/SHAs/actors passed via `env:`); strict regex/path-traversal validation on `release_pr_number` and `release_decision_path` (including `realpathSync` + `lstatSync` non-symlink check inside repo root); all 16 site workflow external action references pinned to 40-char commit SHAs (`0 unpinned`).
- **`scripts/verify-release-approval.mjs`:** Pure Node 22 stdlib with strict RFC 8259 duplicate-key/prototype-pollution/depth/size JSON parser; enforces exact `rtz-release-decision-v1` schema parity (`additionalProperties: false`, required `release_pr_repo`, `release_pr_number`, `test_evidence_sha256`, `artifact_tar_sha256`, and `authorized_human_reviewers[].{github_login, github_user_id, org_id}`); pre-audits `artifact.tar` via GNU `tar --quoting-style=c-maybe -tvf` and `-tf` (rejects non-`-`/`d` entry types, symlinks, hardlinks, quoted/control-char names, `..`, leading `/`, `\`, duplicates, >20k entries, >512 MiB); extracts with `--no-same-owner --no-same-permissions`; verifies 1-to-1 file set and SHA-256 parity against `dist-manifest.json`; enforces latest substantive `APPROVED` review per user (`CHANGES_REQUESTED`/`DISMISSED` revokes prior approval).
- **Exact deployable artifact attestation & pre-deploy parity:** `attest` runs Sigstore `actions/attest-build-provenance` on `.pages-artifact/artifact.tar`, `.release-evidence/dist-manifest.json`, and `src/data/snapshot.json`; `deploy` downloads `github-pages` and asserts `sha256sum .pages-artifact/artifact.tar === needs.attest.outputs.pages_tar_sha256` immediately before `actions/deploy-pages`. (See **`M-07`** below for the remaining operational `artifact.tar` determinism / commit-SHA binding consideration.)

---

## 4. Findings Register (Resolved & Open)

### 4.0 Resolved Findings (6 Total — Verified Closed)

| ID | Prior Severity | Finding | Resolution & Verification |
|---|---|---|---|
| **M-01** | MEDIUM | `security/instructions.py` field-name drift vs `challenges/schemas/agent-instruction-manifest.schema.json`. | **RESOLVED.** `security/instructions.py` now emits and strictly validates the exact 14 canonical `rtz-agent-instruction-manifest-v1` fields (`schema_version`, `manifest_id`, `version`, `origin` `^https://`, `issued_utc`, `expires_utc`, `permitted_capabilities`, all 8 `forbidden_capabilities`, `requires_human_confirmation_for`, `expected_cost_notice`, `instructions_sha256` without embedding mutable `instruction_text`, `signature_scheme`, `key_id`, structured `signature`), rejects unknown fields & inline keys, and is verified by `tests/test_zero_trust_controls.py` (Ed25519 + hybrid ML-DSA-65). |
| **M-02** | MEDIUM | New pure-stdlib security test suites & SBOM check omitted from `open-algorithm-agents/.github/workflows/ci.yml`. | **RESOLVED.** `ci.yml` now executes all 19 pure-stdlib test suites (including `test_security_invariants`, `test_release_gates`, `test_release_rehearsal`, `test_feature_inventory`, `test_zero_trust_controls`, `test_recovery`, `test_sbom`, `test_bench_integrity`) plus `python3 -m tools.sbom --check --no-include-site` and `python3 -m security.release_gates --stage all --expect-blocked-stages ...`. |
| **M-04** | MEDIUM (Pre-Commit CI Blocker) | Contiguous synthetic PAT literal in `security/release_gates.py:803` tripped `tests/test_security.py::test_no_secrets_in_repositories`. | **RESOLVED.** `security/release_gates.py` (`_probe_privacy_sanitizer_behaviour`) now builds `synthetic_token = "ghp" + "_" + ("1234567890" * 3) + "123456"`. Verified **71/71 OK** across all 8 security/integrity suites. |
| **M-05** | MEDIUM | 3-way `rtz-release-decision-v1` field-name drift across `release-decision.schema.json`, `security/release_gates.py`, and `scripts/verify-release-approval.mjs`. | **RESOLVED.** All three now enforce the exact same canonical `rtz-release-decision-v1` contract (`additionalProperties: false`, 13 required fields + optional `notes`, `release_pr_repo`, `release_pr_number`, `test_evidence_sha256`, `artifact_tar_sha256`, and `authorized_human_reviewers[].{github_login, github_user_id, org_id}`). Verified by `tests/test_release_gates.py`, `tests/test_release_rehearsal.py` (8/8), and `tests/unit/release-approval.test.ts` (9/9 Vitest). |
| **M-06** | MEDIUM | `security/release_gates.py::verify_github_approval_evidence()` ignored subsequent `CHANGES_REQUESTED`/`DISMISSED` review revocations. | **RESOLVED.** `security/release_gates.py` now groups substantive reviews (`APPROVED`, `CHANGES_REQUESTED`, `DISMISSED`) chronologically per `user.id` on `site_sha` so later `CHANGES_REQUESTED`/`DISMISSED` revokes an earlier `APPROVED` (ignoring non-substantive `COMMENTED`/`PENDING`), matching `verify-release-approval.mjs`. Verified in `tests/test_release_gates.py` (71/71 OK). |
| **L-07** | LOW (INFO) | `docs/FEATURE_INVENTORY.json` `security-recovery-and-readiness.notes` still referenced `Stage 0 CONDITIONAL`. | **RESOLVED.** Updated `docs/FEATURE_INVENTORY.json` to `Stage 0 HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL; Stages 1-4 BLOCK`. Verified via `tests/test_feature_inventory.py`. |

### 4.1 Open Critical Findings
**None (0 Critical).**

### 4.2 Open High Findings (5 Total: `H-01`–`H-05`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **H-01** | **HIGH** | Stage 0 (human gate), Stages 1–4 | **Zero independent human security approvals & single-founder governance.** Both repos currently have `@Chokyotager` as sole `CODEOWNER`, `required_approving_review_count: 1`, `enforce_admins: false`, and **`0` independent human security approvals recorded** (only AI reviews `@security` and `@verifier`). | Stage 0 remains on **HOLD** until an independent human security reviewer (distinct from author/dispatcher) approves via authenticated GitHub PR review alongside founder approval; Stages 1–4 remain **BLOCKED** until ≥ 1 (Stage 1) / ≥ 2 distinct-org (Stages 2–4) independent human reviewers are active and `enforce_admins: true` + `required_approving_review_count: 2` are enabled. |
| **H-02** | **HIGH** | Stages 2, 3, 4 | **Upstream `bean-lang==0.5.3` `cbean` strict verification crash.** `bean_cbean.verify_cbean_strict` raises `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. | Fails closed safely (does not bypass verification), but blocks strict leaf verification for `cbean` submissions (`A01`, `M02`, and all 35 training families). **Remediation:** Pin upstream-fixed `bean-lang` release in `pyproject.toml` and `tools/sbom.py` before opening any `cbean` race. |
| **H-03** | **HIGH** | Stages 2, 3, 4 | **Unsigned genesis transparency checkpoint & absent external witnesses.** `transparency/checkpoints/latest.json` is an unsigned genesis record; no offline hardware-backed Ed25519 / ML-DSA-65 key ceremony or external witness mirroring has occurred. | Transparency log is not yet cryptographically anchored against repo-rewrite attacks. **Remediation:** Conduct offline key ceremony (keeping private keys out of git/CI), publish signed genesis checkpoint + root keyring, and configure ≥ 1 external witness before Stage 2. |
| **H-04** | **HIGH** | Stages 1, 2, 3, 4 | **No dedicated cgroups v2 / network-free container sandbox yet for untrusted `.sbean` verification or isolated non-runner GPU hosts.** Lean 4's multi-GB virtual address arena is incompatible with POSIX `RLIMIT_AS`/`RLIMIT_DATA`/`RLIMIT_NPROC`; `DEFAULT_DISPATCH_ENABLED = False` and 0 GPU hosts are onboarded. | Untrusted `.sbean` strict verification cannot safely run on developer hosts or shared runners; live GPU benchmarking cannot run safely without isolated non-runner operator hosts. **Remediation:** Provision disposable network-free cgroups v2 verification host before Stage 1 and separate approved isolated GPU operator hosts before Stage 3. |
| **H-05** | **HIGH** | Stages 2, 3, 4 | **Zero races at Maturity Level ≥ 4.** Highest current family is `M03` at Level 3 (`FORMALISED`); `A01` full softmax/BF16/dQ/dK/dV and `M02` full training contracts are not yet formalised with frozen baselines and clean Lean axiom replay. | Opening a competitive race prematurely risks invalid records or unchecked backward paths (and Stages 3–4 depend on Stage 2 maturity). **Remediation:** Complete Level 4/5 specification, frozen baseline, independent reference, and clean Lean 4 axiom replay (`propext`, `Classical.choice`, `Quot.sound` only) before Stage 2. |

### 4.3 Open Medium Findings (2 Total: `M-03`, `M-07`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **M-03** | **MEDIUM** | Stage 0 (non-security / UX) | **`/join/` client JS bundle size (645 KB minified / ~44 KB gzip).** Importing full `src/data/snapshot.json` in `src/lib/sbean.ts` embeds the 144-family snapshot into `/join/` client JS (homepage remains unaffected at `245.9 KB / 500.0 KB` gzip-9). | Non-blocking for security, but ships unnecessary catalogue prose to `/join/`. **Remediation:** Extract a slim build-time `race-contracts-lite.json` map in a future cleanup. |
| **M-07** | **MEDIUM (Operational)** | Stage 0+ (Deploy Flow) | **`deploy.yml` `artifact_tar_sha256` non-determinism & commit-SHA circularity.** `deploy.yml`'s `attest` job binds pre-committed `decision.artifact_tar_sha256` to the runtime `artifact.tar` created by `actions/upload-pages-artifact@v3.0.1` (whose `tar` headers embed live build `mtime`/`uid`/`gid`, making byte-identical pre-computation fragile across runners), AND committing `release/decision.json` inside the target repo changes `github.sha` (preventing `decision.json` from pinning its own commit SHA). | Fails closed safely (blocks unauthorized deploys), **but a live Stage 0 `deploy.yml` run will fail at `attest` unless operationally resolved.** **Remediation (before first live Stage 0 release):** Either (a) bind `decision.json` at PR time to deterministic `dist_manifest_sha256` + `snapshot_sha256` (while `verify-pages-tar` proves 1-to-1 file/hash parity with `artifact.tar` and `attest` -> `deploy` binds the exact runtime `pages_tar_sha256` via Sigstore + `sha256sum`) and store `release/decision.json` outside the built commit (e.g., dedicated release PR/branch/tag); or (b) package `artifact.tar` reproducibly (`--sort=name --mtime=@0 --numeric-owner --owner=0 --group=0`) and separate the decision commit from the built tree SHA. |

### 4.4 Open Low / Methodological / Informational Findings (6 Total: `L-01`–`L-06`)

| ID | Severity | Component | Finding & Honest Scope Caveat |
|---|---|---|---|
| **L-01** | **LOW** | `security/roles.py` | `RoleRegistry.revoke_role()` does not require a `revoked_by: ActorIdentity` parameter (unlike `grant_role()`). Add actor attribution and T5 check before any CLI/API exposure. |
| **L-02** | **LOW** | `security/fairness.py` | `FairQueueScheduler.enqueue()` does not cap `cost_units` standalone (relies on `ContributionFairnessGate`). Enforce a ceiling or `O(1)` deficit skip rounds. |
| **L-03** | **LOW** | `security/privacy.py` | `_PRIVATE_PATH_RE` redacts `/home/`, `/Users/`, `C:\Users\`, but not `/root/` or `/tmp/` traceback paths; `_IPV6_RE` can match colon-separated hex IDs. |
| **L-04** | **LOW** | `transparency/recovery.py` | `reconstruct_clean_state_after_recovery()` assumes callers verified chain hashes/checkpoints via `transparency.log`/`checkpoint`. |
| **L-05** | **LOW** | `optimisers/obean.py` | `_validate_safe_expr()` does not statically validate function argument arity prior to evaluation (runtime errors fail closed safely). |
| **L-06** | **METHODOLOGICAL (INFO)** | `search/expressiveness_bench.py` | **Honest benchmark methodology disclosure (`M03-1`):** Proposal count (`budget`) is matched across Tiers A–C and preprocessing time is included in `wall_seconds` (`t0` captured before pool construction). **However**, Tier B (`_candidate_pairs`) and Tier C (`_candidate_subsets_upto_k`) run **global frequency-ranked candidate-pool enumeration across all rows of `W` outside the proposal count**, with `70%` top-12 frequency-biased mutation sampling on `add` and descending subset-size ordering in Tier C. This measures **representation ceiling plus frequency-guided heuristic search over `W`**, NOT a pure unassisted random walk across representations. |

---

## 5. Top 5 Most Consequential Remaining Trust Assumptions

1. **GitHub Platform & Account Security (Single-Point Root of Trust during Stage 0–1):** GitHub is the only mandatory shared infrastructure. Compromise of maintainer accounts, 2FA/passkeys, or GitHub Pages environment would allow serving altered static files until detected by witnesses. *Mitigation:* Hardware passkey/FIDO2 2FA, protected `main` (`enforce_admins: true` once a second human maintainer joins), authenticated GitHub PR approval in `deploy.yml`, Sigstore attestation on exact `artifact.tar`, and out-of-band signed instruction manifests.
2. **Lean 4 Kernel & Bean Compiler Lowering Trust Boundary:** Independent Lean 4.14.0 kernel replay eliminates trust in contributor search code and `beanc` compilation, **except** for: (a) Lean 4 kernel soundness, (b) faithful human-reviewed correspondence between each Lean specification and problem statement, and (c) the Lean `v4.36.0` vs `v4.14.0` gap & Bean lowering semantics. Compilation is never proof.
3. **Empirical GPU Benchmark Honesty Cannot Be Proved by Signatures Alone:** Asymmetric operator signatures prove *who* signed a payload and payload integrity — **never** that the elapsed GPU timing occurred honestly. *Mitigation:* Multi-org independent replication (`T2`/`T3`), hardware-config-keyed boards, held-out confirmation cases, calibration checks, strict separation from formal work records, and append-only revocation cascades.
4. **Host & Container Isolation for Future Untrusted Verification (Stages 1–3):** Invoking `beanc`, Lean 4, or CUDA compilers on untrusted submissions requires disposable, network-free, cgroups v2 bounded containers on dedicated non-runner hosts (`H-04`).
5. **Social & Governance Sybil Resistance:** Numeric GitHub user IDs and declared `org_id` deduplication prevent trivial self-approval and bot inflation, but cannot cryptographically prove two GitHub accounts belong to separate humans/organisations. *Mitigation:* Off-platform human vetting for `T2`–`T5`, zero privilege escalation from points/rank/volume, and public approval/revocation logs.

---

## 6. Founder-Only Launch Checklist & Final Recommendation

### Stage 0 Static Website — **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL**
The static website content itself has **0 Critical and 0 High technical defects** (Playwright 18/18, Vitest 33/33 incl. `release-approval.test.ts`, `verify-dist` PASS, 71/71 security suites OK, 8/8 offline rehearsal OK, 23/23 SHA-40 Action pins, `open_races == []`, `intake_paused == true`). However, **`0` independent human security approvals are recorded today**, and **`M-07`** remains an operational pre-deploy consideration:

1. **Commit & push reviewed P0-1/P0-2/P0-3 hardening changes:** Commit and push to `main` on both repositories and confirm green GitHub Actions CI (`0` unpinned Actions, `security.release_gates --expect-blocked-stages` passing).
2. **Resolve operational `M-07` before opening the first real Stage 0 release PR:** Choose reproducible tar packaging + out-of-commit decision storage (or bind PR-time `dist_manifest_sha256` + runtime `attest -> deploy` `pages_tar_sha256`) so `deploy.yml` executes cleanly without commit-SHA circularity.
3. **Independent human security approval + founder approval (`H-01`):** An independent **human** security reviewer (distinct from the PR author and workflow dispatcher; AI review never counts) reviews the release PR and this assessment and submits an authenticated GitHub `APPROVED` review on the exact head commit SHA.
4. **Founder-authorised manual Pages deploy & post-deploy check:** Confirm GitHub Pages source is set to **GitHub Actions**, manually dispatch `Deploy GitHub Pages (Manual)` with the approved PR number and decision path, confirm `open_races == []` and `intake_paused == true`, and verify live `/`, `/join.txt`, `/join.sh`, `/agent.txt`, and `/challenges/M03/v1/reference.sbean` bytes match the reviewed commit.

### Stages 1–4 — **KEEP BLOCKED**
Keep public intake (`stage_1_public_intake`), competitive races (`stage_2_competitive_race`), GPU benchmarking (`stage_3_gpu_benchmarking`, `DEFAULT_DISPATCH_ENABLED = False`), and optimiser promotion (`stage_4_optimiser_promotion`, `autonomous_production_promotion_allowed = False`) strictly disabled until `H-01`–`H-05` are genuinely resolved and verified by independent human reviewers.
