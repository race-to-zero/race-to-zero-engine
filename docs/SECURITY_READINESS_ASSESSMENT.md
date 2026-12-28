<!--
Copyright 2026 Race to Zero contributors
SPDX-License-Identifier: Apache-2.0
-->

# Race to Zero — Independent Security Readiness Assessment

- **Assessment date:** 2026-12-28 (UTC) — **Wave S3 Final Independent Security Audit**
- **Assessor role:** Independent AI Security & Integrity Review (`@security`) — read-only assurance audit across Waves Z, ZT, P0, 1, 2, Phase 3, and Wave S1/S2 (no self-approval; zero code edits; zero git operations)
- **Audited repository revisions (explicit pre-push state):**
  - `race-to-zero/open-algorithm-agents`: `main` HEAD `fa67383` (CI Run `52335952807` `success`) **+ uncommitted local Phase 3 & Wave S1/S2 pre-push working tree** (`security/{reviewers.json,release_gates.py,release_rehearsal.py,sandbox.py}`, `challenges/schemas/reviewer-registry.schema.json`, `challenges/corpus/release/` 18 cases, `challenges/contracts/races.json` `D05`/`K07` 36 backward races, `challenges/expansion/`, `checkers/bean/sbean.py`, `checkers/lean/` 62 theorems, `pipeline/{engine,network}.py`, and updated tests/docs)
  - `race-to-zero/race-to-zero.github.io`: `main` HEAD `6fbbd1a` (CI Run `52335927767` `success`) **+ uncommitted local Phase 3D & Wave S2 pre-push working tree** (`.github/workflows/deploy.yml`, `scripts/{verify-release-approval,sync-snapshot}.mjs`, `src/pages/rsi-at-home/index.astro`, `src/pages/races/index.astro`, `src/pages/optimisers/index.astro`, `src/components/Footer.astro`, `src/data/{snapshot,expansion-catalogue}.json`, `src/data/contracts/races.json`, `tests/fixtures/{reviewer-registry.json,release-corpus/}`, and updated unit/E2E tests)
- **Cross-references:**
  - Living 6-column control matrix: [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md)
  - Governed reviewer registry & governance: `security/reviewers.json`, [`docs/GOVERNANCE.md`](GOVERNANCE.md), [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md)
  - Coverage audit, invariants & release gates: [`docs/COVERAGE_AUDIT.md`](COVERAGE_AUDIT.md), [`docs/SECURITY_INVARIANTS.md`](SECURITY_INVARIANTS.md), [`docs/SECURITY_RELEASE_GATES.md`](SECURITY_RELEASE_GATES.md), [`docs/FEATURE_INVENTORY.json`](FEATURE_INVENTORY.json), [`docs/ADR.md`](ADR.md) (ADR-017..021)
- **Governance & AI-vs-Human boundary:**
  - **Independent AI review (COMPLETED):** `@security` and `@verifier` completed independent automated and manual AI technical audits.
  - **Independent human security approval (`0` RECORDED TODAY):** **Independent AI review NEVER counts as independent human security approval.** `security/reviewers.json` honestly records bootstrap state (`@Chokyotager`, GitHub user ID `39216971`, org `race-to-zero-founder`, `1` active reviewer / `1` distinct org / **`0` independent second-org human security reviewers**).
  - **Production autonomy & safety flags:** All four `AUTONOMOUS_*_ENABLED` flags in `pipeline/flags.py` are strictly `False`, `bench.DEFAULT_DISPATCH_ENABLED` is `False`, `open_races == []`, `intake_paused == True`, and `autonomous_production_promotion_allowed == False`.

---

## 1. Executive Summary & Per-Stage Verdicts (Reconciled)

| Stage | Scope | Independent Verdict | Open Findings by ID (Reconciled with §4) | Human Approvals Recorded | Mandatory Blockers / Conditions |
|---|---|---|---|---|---|
| **`stage_0_static_website`** | Public static website (`race-to-zero.github.io`), N03 onboarding, `/join/` validator, `/races/` 144 draft families + 120→113 expansion catalogue, `/rsi-at-home/`, `/optimisers/`, `/agent.txt`, `/verify/`, reviewed M03 `.sbean` downloads — **0 open races, `intake_paused: true`** | **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL** | **0 Critical** · **0 High on static website files** (**1 High governance gate:** `H-01`) · **1 Medium** (`M-03` non-security UX) | **0 / 2** distinct-org human approvals *(AI review does NOT count; `security/reviewers.json` has `1` founder org only)* | 1. Commit & push reviewed Phase 3 / Wave S1–S3 changes to `main` on both repos with green CI (`0` unpinned Actions).<br>2. Onboard an independent second-org human security reviewer into `security/reviewers.json` via a reviewed PR (`H-01`).<br>3. Run `release-candidate.yml`, obtain **2 distinct-org** authenticated human `APPROVED` PR reviews on the detached `rtz-release-decision-v1`, switch Pages source to **GitHub Actions**, manually dispatch non-rebuilding `deploy.yml` (which operationally exercises live `gh attestation verify` for the first time), and verify live `/`, `/join.txt`, and `/join.sh` bytes. |
| **`stage_1_public_intake`** | Public submission intake via GitHub Issues (bounded JSON / `.sbean`) | **BLOCK** | **0 Critical** · **2 High** (`H-01`, `H-04`) · **0 Medium** | **0 / 1** distinct independent human reviewer | Stage 0 prerequisites + `intake_paused=false` review + ≥ 1 independent human reviewer (`H-01`) + dedicated production non-runner `bwrap`+cgroups v2 verification host with `/usr`/`/opt` `bean-lang` (`H-04`). |
| **`stage_2_competitive_race`** | First open competitive race awarding formal work records (`A01`, `M02`, or `M03`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **0 Medium** | **0 / 2** distinct-org independent human reviewers | Stage 1 prerequisites + ≥ 2 distinct-org human reviewers (`H-01`), race at Maturity Level ≥ 4 with clean Lean axiom replay (`H-05`), signed transparency checkpoint & external witness (`H-03`), dedicated production cgroups v2 verification host (`H-04`), and upstream `bean-lang` fix before any `cbean` race (`H-02`). |
| **`stage_3_gpu_benchmarking`** | Federated paired GPU benchmarking (`T1`–`T3`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **0 Medium** | **0 / 2** distinct-org independent human reviewers | Stage 2 prerequisites + dedicated non-runner isolated GPU operator hosts (`DEFAULT_DISPATCH_ENABLED = False`, `H-04`), asymmetric operator keyring (`hmac-sha256` forbidden), calibration & emergency stop verification, and explicit operator GPU unlock. |
| **`stage_4_optimiser_promotion`** | Level 2 (`.obean` v1 / `RSI@home`) optimiser research-archive promotion | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **0 Medium** | **0 / 2** distinct-org independent human reviewers | Full Stage 2 maturity (`security/release_gates.py` enforces `_STAGE_2_CHECKS` + `research_archive_only`) + founder approval; autonomous production promotion is **permanently forbidden** (`autonomous_production_promotion_allowed === False`). |

> **Reconciliation summary:** Total open findings across Section 4 are **0 Critical, 5 High (`H-01`–`H-05`), 1 Medium (`M-03`, non-security UX), and 6 Low/Methodological/Info (`L-01`–`L-06`)**. Eleven prior findings (**`M-01`**, **`M-02`**, **`M-04`**, **`M-05`**, **`M-06`**, **`M-07`**, **`M-08`**, **`L-07`**, **`L-08`**, **`L-09`**, **`L-10`**) are independently verified **RESOLVED** (see §4.0).

---

## 2. Six-Column Control Status Matrix

*(Full asset/component/enforcement mapping is maintained in [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md).)*

| Control Area | Implemented | Unit tested | Integration tested | Operationally demonstrated | Independently approved | Outstanding residual risks |
|---|---|---|---|---|---|---|
| **Static site hygiene, `/rsi-at-home/` trust boundary & `/races/` expansion UI (`verify-dist`, `join.txt`/`join.sh`, 0 `/practice/`)** | **Yes** | **Yes** (Vitest 49/49, `test_security.py`) | **Yes** (Playwright 18/18, real Astro build 161 pages, `245.9 KB / 500 KB`) | **No** (live Pages deploy held) | **No (0 human)** | Compromised maintainer account or Pages origin before external witnesses monitor live hashes (`H-01`); `/join/` bundle size (`M-03`). |
| **Detached 4-schema release gate, `gh attestation verify` + SLSA v1 check, governed `reviewers.json` & non-rebuilding `deploy.yml`** | **Yes** (`M-05`–`M-08`, `L-08` resolved) | **Yes** (18-case Python/Node corpus, `test_release_gates`, `test_release_rehearsal` 8/8, Vitest 25/25) | **Yes** (`test_cross_repo_release_integration.py` `RTZ_REQUIRE_CROSS_REPO=1`: 18/18 parity + real Astro build) | **No** (`release-candidate.yml` / `deploy.yml` & live `gh attestation verify` never dispatched on GitHub) | **No (0 human)** | Live `gh attestation verify` against real Sigstore/Rekor bundles not yet exercised operationally; `security/reviewers.json` has `1` founder org only (`H-01`). |
| **Safe `.sbean` v1 allowlist, 36 dynamic backward contracts (`D05`/`K07` reconciled), M03 v1 & interop converter (`sbean.py`, `convert.py`)** | **Yes** | **Yes** (`test_sbean_interop`, `test_expansion_catalogue`, `sbean-conformance.test.ts` 36 bwd races) | **Yes** (Lean 4.14.0 + v4.36.0 M03 replay; 62 Lean theorems axiom-checked) | **Partial** (local/CI only; intake paused) | **No (0 human)** | Upstream `bean-lang==0.5.3` `cbean` strict crash (`H-02`) and `bean_gbean_v2` `i32 -> f32` lossy lowering (flagged honestly by `convert.py`); 0 races at Maturity Level ≥ 4 (`H-05`). |
| **Disposable CPU sandbox (`security/sandbox.py`: `bwrap` + `systemd-run` cgroups v2 + `realpath`) & `verify_sbean_strict()` wiring** | **Yes** (`L-09` resolved) | **Yes** (`test_sandbox_isolation.py`, fail-closed on missing `bwrap` or cgroups v2 under `RTZ_PRODUCTION_ISOLATION=1`) | **Yes** (live dev-host `bwrap` + `systemd-run` cgroups v2 probe = `true`) | **No** (no dedicated production non-runner host provisioned yet) | **No (0 human)** | Running `verify_sbean_strict()` live inside `bwrap` requires `sys.executable` & `bean-lang` installed under `/usr` or `/opt` (outside `/home`) on a dedicated production worker (`H-04`). |
| **Autonomous data-only pipeline, real Lean 4.14.0 M03 replay, transitive BFS revocation & subsystem suspension (`pipeline/`)** | **Yes** (`L-10b` resolved; all `AUTONOMOUS_*_ENABLED = False`) | **Yes** (`test_autonomous_pipeline.py`) | **Yes** (`test_autonomous_real_m03_proof.py` real Lean 4.14.0 `80 -> 48`; `test_founder_absence_scale.py` 10k-sub & 30-day sims) | **No** (strictly disabled in production; offline temp-dir runs only) | **No (0 human)** | GitHub API/Git bottlenecks above 10k contributors (analytical projection only); single-founder governance (`H-01`). |
| **Decentralised 5-role verification network & dual-key hybrid `Ed25519` + `ML-DSA-65` receipts (`pipeline/network.py`)** | **Yes** (`L-10a` resolved; HMAC/shared-secret/admin-bypass/public-runner forbidden) | **Yes** (`test_verification_network.py`) | **Yes** (live OpenSSL 3.6.5 hybrid `ML-DSA-65` 0 skipped; multiple sigs != formal proof) | **No** (0 external verifier orgs onboarded) | **No (0 human)** | Off-platform Sybil collusion across separate org declarations; requires independent verifier org onboarding. |
| **Signed agent instruction manifests (`security/instructions.py`, `agent-instruction-manifest.schema.json`)** | **Yes** (`M-01` resolved) | **Yes** (`test_zero_trust_controls.py`, Ed25519 + hybrid ML-DSA-65) | **Yes** (schema-conformance verified) | **No** (no offline key ceremony) | **No (0 human)** | Hardware-backed offline signing key & out-of-band keyring distribution pending (`H-03`). |
| **Zero-trust roles, fairness caps, privacy sanitizer & agent comms bridge (`security/`, `comms/`)** | **Yes** | **Yes** (`test_comms`, `test_zero_trust_controls`, `test_security_invariants`) | **Yes** (live behavioural probes in `release_gates.py`) | **No** (intake paused) | **No (0 human)** | `revoke_role` lacks `revoked_by` (`L-01`); standalone `FairQueueScheduler` uncapped (`L-02`); `/root/`/`/tmp/` path redaction (`L-03`). |
| **CI security suites, SBOM & 40-char SHA Action pinning (`ci.yml`, `tools/sbom.py`)** | **Yes** (`M-02`, `M-04` resolved) | **Yes** (`test_sbom.py`, `test_security.py`, `test_feature_inventory.py`) | **Yes** (CI runs `52335952807` & `52335927767`; `tools.sbom --check` 29 pins, 0 unpinned) | **Partial** (active on `main`; Phase 3 / Wave S1–S3 pending push) | **No (0 human)** | `enforce_admins: false` and solo `CODEOWNER` (`H-01`) during bootstrap. |
| **Transparency log, PQ hybrid signing & append-only recovery (`transparency/`)** | **Yes** | **Yes** (`test_transparency.py`, `test_recovery.py`) | **Yes** (end-to-end CAS/Merkle/cascade replay) | **No** (unsigned genesis checkpoint; 0 external witnesses) | **No (0 human)** | Split-view rewrite risk until hardware-backed offline key ceremony + external checkpoint witnesses (`H-03`); caller-verified chain precondition (`L-04`). |
| **Federated paired GPU benchmarking (`bench/`, `T0`–`T3`)** | **Partial** (`DEFAULT_DISPATCH_ENABLED = False`) | **Yes** (`test_bench.py`, `test_bench_integrity.py`) | **Simulated** (9 CPU-only scenarios; 0 CUDA runs) | **No** (0 approved isolated GPU hosts or 2nd operator) | **No (0 human)** | Signatures never prove elapsed-time honesty; requires multi-org replication on dedicated isolated non-runner GPU hosts (`H-04`). |
| **Level 2 `.obean` / `RSI@home` optimiser discovery (`optimisers/`, `research_archive_only`)** | **Yes** (`autonomous_production_promotion_allowed = False`) | **Yes** (`test_optimisers_core`, `test_meta_evolve`, `test_optimiser_lineage`) | **Yes** (CPU-only benchmarks; `pt_emc_probe` honestly unavailable) | **No** (Stage 4 blocked pending Stage 2 maturity) | **No (0 human)** | Static function arity unchecked prior to safe runtime fail-closed (`L-05`); `expressiveness_bench.py` heuristic pool caveat (`L-06`). |

---

## 3. Verification & Offline Rehearsal Results (Executed Independently)

### 3.1 Commands Executed Directly by `@security` (Read-Only)
1. **14 targeted Python security, release, sandbox, network, real M03 Lean & expansion suites (`RTZ_REQUIRE_CROSS_REPO=1`, Conda Python 3.14 + OpenSSL 3.6.5 + Lean 4.14.0) — PASS:**
   ```bash
   PATH="/home/hilbert/.elan/bin:$PATH" RTZ_REQUIRE_CROSS_REPO=1 \
   /home/hilbert/miniconda3/envs/racetozero/bin/python3 -m unittest \
     tests/test_security.py tests/test_security_invariants.py \
     tests/test_release_gates.py tests/test_release_rehearsal.py \
     tests/test_cross_repo_release_integration.py tests/test_zero_trust_controls.py \
     tests/test_recovery.py tests/test_sbom.py tests/test_sandbox_isolation.py \
     tests/test_verification_network.py tests/test_autonomous_pipeline.py \
     tests/test_autonomous_real_m03_proof.py tests/test_expansion_catalogue.py \
     tests/test_ml_pilots.py -q
   ```
   Result: **`Ran 127 tests in 22.182s — OK`** (0 skipped, 0 failures, 0 errors — verified 18/18 Python↔Node release corpus parity + real Astro build + live hybrid `ML-DSA-65` + real Lean 4.14.0 M03 proof replay + live `bwrap`/`systemd-run` sandbox + `D05`/`K07` 36 backward races).
2. **8-Scenario Offline Rehearsal (`python3 -m security.release_rehearsal`) — PASS:** **`8 / 8 OK`** (exit `0`) — see §3.2.
3. **Behavioural Live Gate Audit (`python3 -m security.release_gates --stage all --expect-blocked-stages stage_0_static_website,stage_1_public_intake,stage_2_competitive_race,stage_3_gpu_benchmarking,stage_4_optimiser_promotion`) — PASS (exit `0`):** confirmed all 5 stages remain `BLOCKED` (`fixture_mode=production`, `open_races_count=0`, `intake_paused=True`, `GPU default dispatch disabled=True`, `autonomous_production_promotion_allowed=False`, `independent_human_security_approvals=0`).
4. **Supply-Chain & SBOM Check (`python3 -m tools.sbom --check --include-site`) — PASS:** `lean=leanprover/lean4:v4.14.0 (bean_req=leanprover/lean4:v4.36.0), bean=0.5.3, cubeans=0.1.0a1, actions=7 eng pins + 22 site pins (0 unpinned), node=22.23.4, gpu=not_installed_or_disabled_cpu_pilot`.
5. **Lean 4.14.0 Axiom Audit (`cd checkers/lean && /usr/bin/python3 check_axioms.py`) — PASS:** **`AXIOM CHECK PASSED: 62 theorems verified`** (`39` core + `12` `ClassicalPilots` + `11` `ExpansionPilots`; allowed axioms ONLY: `['Classical.choice', 'Quot.sound', 'propext']`).
6. **Direct Code Audits:** Verified `deploy.yml` (`gh attestation verify` + `--verify-attestation-output` + `--reviewer-registry` + `final_pages_tar_sha256` on `.pages-artifact/artifact.tar`; zero `stmtText.includes`, zero rebuild, zero inline `${{ }}`), `security/reviewers.json` (`@Chokyotager`, ID `39216971`, 1 org bootstrap), `security/sandbox.py` (`realpath` + `require_cgroup_limits`), `checkers/bean/sbean.py` (sandboxed `verify_sbean_strict`), `pipeline/engine.py` (transitive BFS `find_dependent_discoveries`), `pipeline/network.py` (dual-key `ML-DSA-65`), `challenges/contracts/races.json` (`D05=True ['dStudent_logits']`, `K07=False`, `36` backward races), and `src/pages/rsi-at-home/index.astro` (zero raw HTML sinks, explicit `autonomous_production_promotion_allowed: false` research-archive boundary, verbatim principle & unpaid notice).

### 3.2 Offline 8-Scenario Rehearsal Results (`SYNTHETIC REHEARSAL FIXTURE — NOT REAL APPROVAL`)

> **Disclaimer:** Every row below ran offline in `security/release_rehearsal.py` using synthetic GitHub PR/review JSON and a temporary deterministic `dist.tar`. **Zero real GitHub approvals or live deployments occurred.**

| # | Scenario ID | Expected | Actual | Result | What Was Verified |
|---|---|---|---|---|---|
| 1 | `1_valid_synthetic_stage0_rehearsal` | `PASS` | `PASS` | **OK** | Valid 4-schema detached release bundle + governed reviewer registry, real `snapshot.json` + deterministic `artifact.tar`, 2 distinct-org synthetic human reviews |
| 2 | `2_missing_github_approval` | `BLOCKED` | `BLOCKED` | **OK** | Empty `github_reviews` fails closed (`no_valid_github_human_approvals`) |
| 3 | `3_stale_commit_and_expired_decision` | `BLOCKED` | `BLOCKED` | **OK** | Stale `commit_id` and past `expires_utc` rejected |
| 4 | `4_inconsistent_eng_sha_snapshot_and_tampered_tar` | `BLOCKED` | `BLOCKED` | **OK** | Mismatched `eng_repo_commit_sha`, altered `snapshot.json`, and 1-byte tampered `artifact.tar` rejected |
| 5 | `5_self_approval_dispatcher_bot_ai_unauthorised` | `BLOCKED` | `BLOCKED` | **OK** | All 5 variants (`pr_author_self`, `dispatcher_self`, `bot_account`, `ai_agent_login`, `unauthorised_user`) rejected |
| 6 | `6_stale_or_failing_test_evidence` | `BLOCKED` | `BLOCKED` | **OK** | Failed check (`sbean_conformance_13_of_13=False`) and expired `test_evidence` rejected |
| 7 | `7_stage1_missing_cgroups_v2_isolation` | `BLOCKED` | `BLOCKED` | **OK** | Stage 1 fails closed without `dedicated_non_runner_host_cgroups_v2=True` |
| 8 | `8_stage4_missing_stage2_maturity_and_autonomous_promo_true` | `BLOCKED` | `BLOCKED` | **OK** | Stage 4 fails closed when Stage 2 maturity is missing and when `autonomous_production_promotion_allowed=True` |

---

## 4. Findings Register (Resolved & Open)

### 4.0 Resolved Findings (11 Total — Independently Verified Closed)

| ID | Prior Severity | Finding | Resolution & Honest Verification Note |
|---|---|---|---|
| **M-01** | MEDIUM | `security/instructions.py` field-name drift vs `agent-instruction-manifest.schema.json`. | **RESOLVED.** Exact 14-field canonical schema parity verified in `tests/test_zero_trust_controls.py` (Ed25519 + hybrid ML-DSA-65). |
| **M-02** | MEDIUM | Pure-stdlib security suites & SBOM check omitted from `open-algorithm-agents/.github/workflows/ci.yml`. | **RESOLVED.** `ci.yml` executes all 30 pure-stdlib suites + `tools.sbom --check --no-include-site` + `security.release_gates --expect-blocked-stages`. |
| **M-04** | MEDIUM | Contiguous synthetic token literal in `security/release_gates.py` tripped `test_no_secrets_in_repositories`. | **RESOLVED.** Constructed dynamically in `_probe_privacy_sanitizer_behaviour()`; `test_security.py` passes cleanly. |
| **M-05** | MEDIUM | 3-way `rtz-release-decision-v1` field-name drift across schema, Python gate, and Node deploy gate. | **RESOLVED.** All 5 canonical schemas (`dist-manifest`, `artifact-evidence`, `test-evidence`, `release-decision`, `reviewer-registry`) enforced identically in Python & Node, verified across all 18 shared corpus cases (`test_cross_repo_release_integration.py` + `release-conformance.test.ts`). |
| **M-06** | MEDIUM | `security/release_gates.py::verify_github_approval_evidence()` ignored `CHANGES_REQUESTED`/`DISMISSED` revocations. | **RESOLVED.** Chronological latest-substantive-review tracking per `user.id` verified (corpus case 11). |
| **M-07** | MEDIUM | `deploy.yml` `artifact_tar_sha256` non-determinism & commit-SHA circularity. | **RESOLVED.** Split into immutable `release-candidate.yml` (deterministic GNU `tar`, `artifact-evidence.json`, `release-candidate` artifact) + non-rebuilding `deploy.yml` consuming detached `rtz-release-decision-v1`. |
| **M-08** | MEDIUM | `deploy.yml` verified attestations via REST API JSON substring search rather than cryptographic Sigstore/DSSE verification. | **RESOLVED IN CODE.** `deploy.yml` (lines 207–254) now executes cryptographic `gh attestation verify --repo ... --signer-workflow .../.github/workflows/release-candidate.yml --format json` piped into structured SLSA v1 verification (`verifyAttestationStatement()` in `verify-release-approval.mjs`, zero `stmtText.includes`). *Operational note:* Live Sigstore/Rekor verification will be operationally exercised only when the first real `release-candidate.yml` runs on GitHub. |
| **L-07** | LOW | `docs/FEATURE_INVENTORY.json` `security-recovery-and-readiness.notes` said `Stage 0 CONDITIONAL`. | **RESOLVED.** Updated to `HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL`. |
| **L-08** | LOW | `deploy.yml` `deploy` job hashed candidate tar rather than uploaded `github-pages` tar. | **RESOLVED.** `attest` verifies & Sigstore-attests `.pages-artifact/artifact.tar` directly and emits `final_pages_tar_sha256`; `deploy` downloads `github-pages` and asserts `sha256sum .pages-artifact/artifact.tar === final_pages_tar_sha256` immediately before `actions/deploy-pages`. |
| **L-09** | LOW | `security/sandbox.py` cgroup v2 silent fallback & `extra_ro_binds` `normpath` vs `realpath`. | **RESOLVED IN CODE.** `_validate_extra_ro_bind` & `_validate_trusted_toolchain_bind` enforce both `normpath` and `realpath`; `require_cgroup_limits` fails closed (`cgroup_v2_limits_unavailable`) under `RTZ_PRODUCTION_ISOLATION=1`; `verify_sbean_strict()` routes through `run_isolated_cpu_command()`. *Operational note:* Live `bwrap` execution of `verify_sbean_strict()` requires `/usr` or `/opt` `bean-lang` on a dedicated production worker (`H-04`). |
| **L-10** | LOW | `pipeline/network.py` hybrid `ML-DSA-65` dual-key support & `pipeline/engine.py` direct-child-only revocation. | **RESOLVED.** `VerificationOperator` now supports `ml_dsa_65_public_key_pem`/`ml_dsa_65_key_id` verified live under OpenSSL 3.6.5 (`test_verification_network.py`, 0 skipped); `AutonomousPipeline.revoke_discovery()` delegates to `transparency.recovery.find_dependent_discoveries()` for full cycle-safe transitive BFS. |

### 4.1 Open Critical Findings
**None (0 Critical).**

### 4.2 Open High Findings (5 Total: `H-01`–`H-05`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **H-01** | **HIGH** | Stage 0 (human gate), Stages 1–4 | **Zero independent human security approvals & single-founder governance.** Both repos currently have `@Chokyotager` as sole `CODEOWNER`, `required_approving_review_count: 1`, `enforce_admins: false`, and `security/reviewers.json` lists only `@Chokyotager` (`github_user_id: 39216971`, `1` org; **`0` independent second-org human security reviewers**). | Stage 0 remains on **HOLD** until an independent second-org human security reviewer is onboarded to `security/reviewers.json` via reviewed PR and **2 distinct-org** human reviewers approve the release PR; Stages 1–4 remain **BLOCKED** until independent human maintainers join `CODEOWNERS` and `enforce_admins: true` + `required_approving_review_count: 2` are enabled. |
| **H-02** | **HIGH** | Stages 2, 3, 4 | **Upstream `bean-lang==0.5.3` `cbean` strict verification crash.** `bean_cbean.verify_cbean_strict` raises `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. | Fails closed safely (does not bypass verification), but blocks strict leaf verification for `cbean` submissions (`A01`, `M02`, and all 36 training backward families). **Remediation:** Pin upstream-fixed `bean-lang` release in `pyproject.toml` and `tools/sbom.py` before opening any `cbean` race. |
| **H-03** | **HIGH** | Stages 2, 3, 4 | **Unsigned genesis transparency checkpoint & absent external witnesses.** `transparency/checkpoints/latest.json` is an unsigned genesis record; no offline hardware-backed Ed25519 / ML-DSA-65 key ceremony or external witness mirroring has occurred. | Transparency log is not yet cryptographically anchored against repo-rewrite attacks. **Remediation:** Conduct offline key ceremony (keeping private keys out of git/CI), publish signed genesis checkpoint + root keyring, and configure ≥ 1 external witness before Stage 2. |
| **H-04** | **HIGH** | Stages 1, 2, 3, 4 | **No dedicated production non-runner `bwrap`+cgroups v2 verification host or isolated GPU operator hosts provisioned yet.** Although `security/sandbox.py` is wired into `verify_sbean_strict()` and verified locally, live `bwrap` execution requires `sys.executable` & `bean-lang` installed under `/usr` or `/opt` (outside `/home`) on a dedicated production host with `RTZ_PRODUCTION_ISOLATION=1`, and `bench.DEFAULT_DISPATCH_ENABLED = False` (0 isolated GPU hosts). | Untrusted public `.sbean` verification and live GPU benchmarking cannot safely run without dedicated isolated non-runner hosts. **Remediation:** Provision a dedicated non-runner verification host (`/usr`/`/opt` toolchain + `RTZ_PRODUCTION_ISOLATION=1`) before Stage 1, and onboard ≥ 2 independent isolated GPU operator hosts before Stage 3. |
| **H-05** | **HIGH** | Stages 2, 3, 4 | **Zero races at Maturity Level ≥ 4.** Highest current family is `M03` at Level 3 (`FORMALISED`); `A01` full softmax/BF16/dQ/dK/dV and `M02` full training contracts are not yet formalised with frozen baselines and clean Lean axiom replay. | Opening a competitive race prematurely risks invalid records or unchecked backward paths (Stages 3–4 require full Stage 2 maturity). **Remediation:** Complete Level 4/5 evidence-backed maturity, frozen baseline, independent reference, and clean Lean 4 axiom replay before Stage 2. |

### 4.3 Open Medium Findings (1 Total: `M-03`, Non-Security UX)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **M-03** | **MEDIUM** | Stage 0 (non-security / UX) | **`/join/` client JS bundle size (645 KB minified / ~44 KB gzip).** Importing full `src/data/snapshot.json` in `src/lib/sbean.ts` embeds the 144-family snapshot into `/join/` client JS (homepage unaffected at `245.9 KB / 500.0 KB` gzip-9). | Non-blocking for security, but ships unnecessary catalogue prose to `/join/`. **Remediation:** Extract a slim build-time `race-contracts-lite.json` map in a future cleanup. |

### 4.4 Open Low / Methodological / Informational Findings (6 Total: `L-01`–`L-06`)

| ID | Severity | Component | Finding & Honest Scope Caveat |
|---|---|---|---|
| **L-01** | **LOW** | `security/roles.py` | `RoleRegistry.revoke_role()` lacks a `revoked_by: ActorIdentity` parameter (unlike `grant_role()`). Add actor attribution and T5 check before any CLI/API exposure. |
| **L-02** | **LOW** | `security/fairness.py` | `FairQueueScheduler.enqueue()` does not cap `cost_units` standalone (relies on `ContributionFairnessGate`). Enforce a ceiling or `O(1)` deficit skip rounds. |
| **L-03** | **LOW** | `security/privacy.py` | `_PRIVATE_PATH_RE` redacts `/home/`, `/Users/`, `C:\Users\`, but not `/root/` or `/tmp/` traceback paths; `_IPV6_RE` can match colon-separated hex IDs. |
| **L-04** | **LOW** | `transparency/recovery.py` | `reconstruct_clean_state_after_recovery()` assumes callers verified chain hashes/checkpoints via `transparency.log`/`checkpoint`. |
| **L-05** | **LOW** | `optimisers/obean.py` | `_validate_safe_expr()` does not statically validate function argument arity prior to evaluation (runtime errors fail closed safely). |
| **L-06** | **METHODOLOGICAL (INFO)** | `search/expressiveness_bench.py` | **Honest benchmark methodology disclosure (`M03-1`):** Proposal count (`budget`) is matched across Tiers A–C and preprocessing time is included in `wall_seconds` (`t0` captured before pool construction). **However**, Tier B (`_candidate_pairs`) and Tier C (`_candidate_subsets_upto_k`) run **global frequency-ranked candidate-pool enumeration across all rows of `W` outside the proposal count**, with `70%` top-12 frequency-biased mutation sampling on `add` and descending subset-size ordering in Tier C. Measures **representation ceiling plus frequency-guided heuristic search over `W`**, NOT a pure unassisted random walk. |

---

## 5. Top 5 Most Consequential Remaining Trust Assumptions

1. **GitHub Platform & Account Security (Single-Point Root of Trust during Stage 0–1):** GitHub is the only mandatory shared infrastructure. Compromise of maintainer accounts, 2FA/passkeys, or GitHub Pages environment would allow serving altered static files until detected by external witnesses. *Mitigation:* Hardware passkey/FIDO2 2FA, protected `main` (`enforce_admins: true` once a second human maintainer joins), detached `release-candidate.yml` + non-rebuilding `deploy.yml` (`gh attestation verify` + governed `security/reviewers.json`), and out-of-band signed instruction manifests.
2. **Lean 4 Kernel & Bean Compiler Lowering Trust Boundary:** Independent Lean 4.14.0 kernel replay eliminates trust in contributor search code and `beanc` compilation, **except** for: (a) Lean 4 kernel soundness, (b) faithful human-reviewed correspondence between each Lean specification and problem statement, and (c) the Lean `v4.36.0` vs `v4.14.0` gap & Bean lowering semantics. Compilation is never proof.
3. **Empirical GPU Benchmark Honesty Cannot Be Proved by Signatures Alone:** Asymmetric operator signatures prove *who* signed a payload and payload integrity — **never** that the elapsed GPU timing occurred honestly. *Mitigation:* Multi-org independent replication (`T2`/`T3`), hardware-config-keyed boards, held-out confirmation cases, calibration checks, strict separation from formal work records, and append-only revocation cascades.
4. **Host & Container Isolation for Future Untrusted Verification (Stages 1–3):** Invoking `beanc`, Lean 4, or CUDA compilers on untrusted submissions requires dedicated non-runner hosts running `bwrap` + `systemd-run` cgroups v2 (`RTZ_PRODUCTION_ISOLATION=1`) with system `/usr`/`/opt` toolchains (`H-04`).
5. **Social & Governance Sybil Resistance:** Numeric GitHub user IDs and declared `org_id` deduplication prevent trivial self-approval and bot inflation, but cannot cryptographically prove two GitHub accounts belong to separate humans/organisations. *Mitigation:* Off-platform human vetting for `security/reviewers.json` and `T2`–`T5` roles, zero privilege escalation from points/rank/volume, and public approval/revocation logs.

---

## 6. Founder-Only Launch Checklist & Final Recommendation

### Stage 0 Static Website — **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL**
Technical security review found **0 Critical, 0 High, and 0 security Medium code defects** across the Stage 0 static website and release-verification surface (`127/127` targeted Python tests OK with `RTZ_REQUIRE_CROSS_REPO=1`, `49/49` Vitest OK, `18/18` Playwright OK, `62/62` Lean theorems axiom-checked, `8/8` offline rehearsal OK, `29/29` SHA-40 Action pins, `open_races == []`, `intake_paused == true`, all `AUTONOMOUS_*_ENABLED == False`). However, **`0` independent human security approvals are recorded today**:

1. **Commit & push reviewed Phase 3 / Wave S1–S3 changes:** Commit and push to `main` on both repositories and verify green GitHub Actions CI (`0` unpinned Actions, `security.release_gates --expect-blocked-stages` passing).
2. **Onboard an independent second-org human security reviewer (`H-01`):** Add a vetted second-organisation human reviewer to `security/reviewers.json` (and `CODEOWNERS`) via a reviewed PR.
3. **Immutable candidate build + 2 distinct-org human PR approvals:** Run `release-candidate.yml`, open a release PR carrying the detached `rtz-release-decision-v1`, `rtz-test-evidence-v1`, and governed `reviewer-registry.json`, and obtain authenticated GitHub `APPROVED` reviews from **2 distinct-org authorised human reviewers** (distinct from PR author and dispatcher; AI review never counts).
4. **Founder-authorised manual Pages deploy & post-deploy check:** Confirm GitHub Pages source is **GitHub Actions**, manually dispatch non-rebuilding `deploy.yml` (confirming live `gh attestation verify` and `final_pages_tar_sha256` pass), confirm `open_races == []` and `intake_paused == true`, and verify live `/`, `/join.txt`, `/join.sh`, `/agent.txt`, `/rsi-at-home/`, and `/challenges/M03/v1/reference.sbean` bytes match the reviewed candidate.

### Stages 1–4 — **KEEP BLOCKED**
Keep public intake (`stage_1_public_intake`), competitive races (`stage_2_competitive_race`), GPU benchmarking (`stage_3_gpu_benchmarking`, `DEFAULT_DISPATCH_ENABLED = False`), optimiser promotion (`stage_4_optimiser_promotion`, `autonomous_production_promotion_allowed = False`), and autonomous data pipeline (`AUTONOMOUS_*_ENABLED = False`) strictly disabled until `H-01`–`H-05` are genuinely resolved and independently approved by humans.
