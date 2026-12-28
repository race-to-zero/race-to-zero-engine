<!--
Copyright 2026 Race to Zero contributors
SPDX-License-Identifier: Apache-2.0
-->

# Race to Zero — Independent Security Readiness Assessment

- **Assessment date:** 2026-12-28 (UTC) — **Wave 3 Independent Security Re-Audit**
- **Assessor role:** Independent AI Security & Integrity Review (`@security`) — read-only assurance re-audit of Waves Z, ZT, P0, 1, and 2 (no self-approval; zero code edits; zero git operations)
- **Audited repository revisions (explicit pre-push state):**
  - `race-to-zero/open-algorithm-agents`: `main` HEAD `9394b99` (CI Run `52329931575` `success`) **+ uncommitted local Wave 1 / Wave 2 / Wave 3 working tree** (`challenges/schemas/{dist-manifest,artifact-evidence,test-evidence,release-decision}.schema.json`, `challenges/corpus/release/`, `security/{release_gates,release_rehearsal,sandbox}.py`, `checkers/bean/convert.py`, `pipeline/{flags,policies,boundaries,abuse,reconciler,engine,network,scale_sim}.py`, `tests/test_{cross_repo_release_integration,autonomous_pipeline,founder_absence_scale,verification_network,sandbox_isolation,sbean_interop}.py`, and Wave 3 docs)
  - `race-to-zero/race-to-zero.github.io`: `main` HEAD `51833fc` (CI Run `52329439730` `success`) **+ uncommitted local Wave 2 working tree** (`.github/workflows/{release-candidate,deploy}.yml`, `scripts/{verify-release-approval,sync-snapshot}.mjs`, `tests/unit/{release-approval,release-conformance}.test.ts`, `tests/fixtures/release-corpus/`, `AGENTS.md`)
- **Cross-references:**
  - Living 6-column control matrix: [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md)
  - Feature & module inventory: [`docs/FEATURE_INVENTORY.json`](FEATURE_INVENTORY.json)
  - Security invariants, release gates & ADRs: [`docs/SECURITY_INVARIANTS.md`](SECURITY_INVARIANTS.md), [`docs/SECURITY_RELEASE_GATES.md`](SECURITY_RELEASE_GATES.md), [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md), [`docs/ADR.md`](ADR.md) (ADR-017..019)
- **Governance & AI-vs-Human boundary:**
  - **Independent AI review (COMPLETED):** `@security` and `@verifier` completed independent automated and manual AI technical audits.
  - **Independent human security approval (`0` RECORDED TODAY):** **Independent AI review NEVER counts as independent human security approval.** Zero independent human security approvals and zero founder release approvals are recorded today.
  - **Production autonomy flags:** All four `AUTONOMOUS_*_ENABLED` flags in `pipeline/flags.py` are strictly `False`, `bench.DEFAULT_DISPATCH_ENABLED` is `False`, `open_races == []`, `intake_paused == True`, and `autonomous_production_promotion_allowed == False`.
  - **Expressiveness preservation:** Wave P0 / Wave 1 / Wave 2 hardening changes touch zero `.sbean` AST expressiveness rules or Level 2 `.obean` optimiser search spaces; `checkers/bean/convert.py` preserves `validate_sbean()` safety and flags upstream lossy conversions honestly.

---

## 1. Executive Summary & Per-Stage Verdicts (Reconciled)

| Stage | Scope | Independent Verdict | Open Findings by ID (Reconciled with §4) | Human Approvals Recorded | Mandatory Blockers / Conditions |
|---|---|---|---|---|---|
| **`stage_0_static_website`** | Public static website (`race-to-zero.github.io`), N03 onboarding, `/join/` local validator, `/races/` 144 draft catalogue, `/agent.txt`, `/optimisers/`, `/verify/`, reviewed M03 `.sbean` downloads — **0 open races, `intake_paused: true`** | **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL** | **0 Critical** · **0 High on static website files** (**1 High governance gate:** `H-01`) · **2 Medium** (`M-03`, `M-08`) | **0 / 2** distinct-org human approvals *(AI review does NOT count)* | 1. Commit & push reviewed Wave 1–3 changes to `main` on both repos with green CI (`0` unpinned Actions).<br>2. Harden `deploy.yml` attestation check (`M-08`: use cryptographic `gh attestation verify` pinning `release-candidate.yml` / structured SLSA fields, plus `L-08` pre-deploy hash on `.pages-artifact/artifact.tar`) before first live Stage 0 deploy.<br>3. Run `release-candidate.yml`, obtain **2 distinct-org** authenticated human `APPROVED` PR reviews (`H-01`) on the detached `rtz-release-decision-v1`, switch Pages source to **GitHub Actions**, manually dispatch non-rebuilding `deploy.yml`, and verify live `/`, `/join.txt`, and `/join.sh` bytes. |
| **`stage_1_public_intake`** | Public submission intake via GitHub Issues (bounded JSON / `.sbean`) | **BLOCK** | **0 Critical** · **2 High** (`H-01`, `H-04`) · **1 Medium** (`M-08`) | **0 / 1** distinct independent human reviewer | Stage 0 prerequisites + `intake_paused=false` review + ≥ 1 independent human reviewer (`H-01`) + production non-runner `bwrap`+cgroups v2 verification host wired into `verify_sbean_strict()` (`H-04`). |
| **`stage_2_competitive_race`** | First open competitive race awarding formal work records (`A01`, `M02`, or `M03`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-08`) | **0 / 2** distinct-org independent human reviewers | Stage 1 prerequisites + ≥ 2 distinct-org human reviewers (`H-01`), race at Maturity Level ≥ 4 with clean Lean axiom replay (`H-05`), signed transparency checkpoint & external witness (`H-03`), production cgroups v2 container sandbox (`H-04`), and upstream `bean-lang` fix before any `cbean` race (`H-02`). |
| **`stage_3_gpu_benchmarking`** | Federated paired GPU benchmarking (`T1`–`T3`) | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-08`) | **0 / 2** distinct-org independent human reviewers | Stage 2 prerequisites + dedicated non-runner isolated GPU operator hosts (`DEFAULT_DISPATCH_ENABLED = False`, `H-04`), asymmetric operator keyring (`hmac-sha256` forbidden), calibration & emergency stop verification, and explicit operator GPU unlock. |
| **`stage_4_optimiser_promotion`** | Level 2 (`.obean` v1) optimiser research-archive promotion | **BLOCK** | **0 Critical** · **5 High** (`H-01`, `H-02`, `H-03`, `H-04`, `H-05`) · **1 Medium** (`M-08`) | **0 / 2** distinct-org independent human reviewers | Full Stage 2 maturity (`security/release_gates.py` enforces `_STAGE_2_CHECKS` + `research_archive_only`) + founder approval; autonomous production promotion is **permanently forbidden** (`autonomous_production_promotion_allowed === False`). |

> **Reconciliation summary:** Total open findings across Section 4 are **0 Critical, 5 High (`H-01`–`H-05`), 2 Medium (`M-03`, `M-08`), and 9 Low/Methodological/Info (`L-01`–`L-06`, `L-08`–`L-10`)**. Seven prior findings (**`M-01`**, **`M-02`**, **`M-04`**, **`M-05`**, **`M-06`**, **`M-07`**, and **`L-07`**) are verified **RESOLVED** (see §4.0).

---

## 2. Six-Column Control Status Matrix

*(Full asset/enforcement/trust-assumption mapping is maintained in [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md).)*

| Control Area | Implemented | Unit tested | Integration tested | Operationally demonstrated | Independently approved | Outstanding residual risks |
|---|---|---|---|---|---|---|
| **Static site hygiene & starter helpers (`verify-dist`, `join.txt`/`join.sh`, 0 `/practice/`, JSON `<` escaping)** | **Yes** | **Yes** (Vitest 44/44, `test_security.py`) | **Yes** (Playwright 18/18, real Astro build) | **No** (live Pages deploy held) | **No (0 human)** | Compromised maintainer account or Pages origin before external witnesses monitor live hashes (`H-01`); `/join/` bundle size (`M-03`). |
| **Detached 4-schema release verification & non-rebuilding deploy (`release-candidate.yml`, `deploy.yml`, `release_gates.py`, `verify-release-approval.mjs`)** | **Yes** (`M-07` resolved) | **Yes** (12-case Python/Node corpus, Vitest 20/20, `test_release_gates`, `test_release_rehearsal` 8/8) | **Yes** (`test_cross_repo_release_integration.py` real Astro build + tampered tar/missing attestation/1-reviewer checks) | **No** (workflows never dispatched live) | **No (0 human)** | `deploy.yml` parses REST API DSSE payload via substring check instead of cryptographic `gh attestation verify` (`M-08`); `deploy` job hashes candidate tar rather than `github-pages` tar (`L-08`). |
| **Safe `.sbean` v1 allowlist, resource analyzer, 35 backward contracts & interop converter (`sbean.py`, `convert.py`, `sbean.ts`)** | **Yes** | **Yes** (`test_sbean_interop`, 13-fixture corpus, `test_security_invariants`) | **Yes** (Lean 4.14.0 + v4.36.0 M03 replay) | **Partial** (local/CI only; intake paused) | **No (0 human)** | Upstream `bean-lang==0.5.3` `cbean` strict crash (`H-02`) and `bean_gbean_v2` `i32 -> f32` lossy lowering (detected & flagged honestly by `convert.py`). |
| **Disposable CPU sandbox (`security/sandbox.py`: `bwrap` + `systemd-run` cgroups v2 + `rlimit`)** | **Yes** | **Yes** (`test_sandbox_isolation.py`, fail-closed when `bwrap` missing) | **Yes** (live dev-host `bwrap` + `systemd-run` cgroups v2 probe = `true`) | **No** (not yet provisioned on dedicated non-runner prod host or wired into `verify_sbean_strict`) | **No (0 human)** | Silent fallback to `systemd_run_cgroup_v2=False` on hosts lacking user D-Bus (`L-09`); `extra_ro_binds` uses `normpath` vs `realpath` (`L-09`); production host absent (`H-04`). |
| **Autonomous data-only pipeline & subsystem suspension (`pipeline/{flags,policies,boundaries,abuse,reconciler,engine,scale_sim}.py`)** | **Yes** (all `AUTONOMOUS_*_ENABLED = False`) | **Yes** (`test_autonomous_pipeline.py`) | **Yes** (`test_founder_absence_scale.py`: primary acceptance, 10k-sub sim, 30-day absence sim) | **No** (strictly disabled in production; offline temp-dir sims only) | **No (0 human)** | `revoke_discovery()` flags direct children only vs transitive BFS (`L-10`); GitHub API/Git bottlenecks above 10k contributors (analytical projection only). |
| **Decentralised 5-role verification network & asymmetric receipts (`pipeline/network.py`)** | **Yes** (HMAC/shared-secret/admin-bypass/public-runner forbidden) | **Yes** (`test_verification_network.py`) | **Yes** (synthetic 5-operator Ed25519 demo; multiple sigs != formal proof) | **No** (0 external verifier orgs onboarded) | **No (0 human)** | Sybil collusion across separate org declarations; hybrid ML-DSA-65 network verification needs dual-key operator record (`L-10`). |
| **Signed agent instruction manifests (`security/instructions.py`, `agent-instruction-manifest.schema.json`)** | **Yes** (`M-01` resolved) | **Yes** (`test_zero_trust_controls.py`, Ed25519 + hybrid ML-DSA-65) | **Yes** (schema-conformance verified) | **No** (no offline key ceremony) | **No (0 human)** | No hardware-backed offline signing key or out-of-band keyring distribution yet (`H-03`). |
| **Zero-trust roles, fairness caps, privacy sanitizer & agent comms bridge (`security/`, `comms/`)** | **Yes** | **Yes** (`test_comms`, `test_zero_trust_controls`, `test_security_invariants`) | **Yes** (live behavioural probes in `release_gates.py`) | **No** (intake paused) | **No (0 human)** | `revoke_role` lacks `revoked_by` (`L-01`); standalone `FairQueueScheduler` uncapped (`L-02`); `/root/`/`/tmp/` path redaction (`L-03`). |
| **CI security suites, SBOM & 40-char SHA Action pinning (`ci.yml`, `tools/sbom.py`)** | **Yes** (`M-02` & `M-04` resolved) | **Yes** (`test_sbom.py`, `test_security.py`, `test_feature_inventory.py`) | **Yes** (CI runs `52329931575` & `52329439730`; `tools.sbom --check` 29 pins, 0 unpinned) | **Partial** (active on `main`; Wave 1–3 pending push) | **No (0 human)** | `enforce_admins: false` and solo `CODEOWNER` (`H-01`) during bootstrap. |
| **Transparency log, PQ hybrid signing & append-only recovery (`transparency/`)** | **Yes** | **Yes** (`test_transparency.py`, `test_recovery.py`) | **Yes** (end-to-end CAS/Merkle/cascade replay) | **No** (unsigned genesis checkpoint; 0 external witnesses) | **No (0 human)** | Split-view rewrite risk until hardware-backed offline key ceremony + external checkpoint witnesses (`H-03`); caller-verified chain precondition (`L-04`). |
| **Federated paired GPU benchmarking (`bench/`, `T0`–`T3`)** | **Partial** (`DEFAULT_DISPATCH_ENABLED = False`) | **Yes** (`test_bench.py`, `test_bench_integrity.py`) | **Simulated** (9 CPU-only scenarios; 0 CUDA runs) | **No** (0 approved isolated GPU hosts or 2nd operator) | **No (0 human)** | Signatures never prove elapsed-time honesty; requires multi-org replication on dedicated isolated non-runner GPU hosts (`H-04`). |
| **Level 2 `.obean` optimiser discovery (`optimisers/`, `research_archive_only`)** | **Yes** (`autonomous_production_promotion_allowed = False`) | **Yes** (`test_optimisers_core`, `test_meta_evolve`, `test_optimiser_lineage`) | **Yes** (CPU-only benchmarks; `pt_emc_probe` honestly unavailable) | **No** (Stage 4 blocked pending Stage 2 maturity) | **No (0 human)** | Static function arity unchecked prior to safe runtime fail-closed (`L-05`); `expressiveness_bench.py` heuristic pool caveat (`L-06`). |

---

## 3. Verification & Offline Rehearsal Results (Executed Independently)

### 3.1 Commands Executed Directly by `@security` (Read-Only)
1. **14 targeted Python security, release, pipeline, sandbox & interop suites (110 tests) — PASS:**
   ```bash
   /home/hilbert/miniconda3/envs/racetozero/bin/python3 -m unittest \
     tests/test_security.py tests/test_security_invariants.py \
     tests/test_release_gates.py tests/test_release_rehearsal.py \
     tests/test_cross_repo_release_integration.py tests/test_zero_trust_controls.py \
     tests/test_recovery.py tests/test_sbom.py tests/test_feature_inventory.py \
     tests/test_autonomous_pipeline.py tests/test_founder_absence_scale.py \
     tests/test_verification_network.py tests/test_sandbox_isolation.py \
     tests/test_sbean_interop.py -q
   ```
   Result: **`Ran 110 tests in 10.558s — OK`** (includes real Astro `npm run build`, 12-case Python/Node release corpus parity, 10k-submission & 30-day founder-absence simulations, live `bwrap`+`systemd-run` sandbox isolation, and `.sbean` interop round-trips).
2. **Website unit & release conformance tests (`race-to-zero.github.io`, `npm test`) — PASS:** **`4/4 files, 44/44 tests passed in 518ms`** (`scoring` 22, `sbean-conformance` 2, `release-approval` 7, `release-conformance` 13 covering all 12 corpus cases).
3. **8-Scenario Offline Rehearsal (`python3 -m security.release_rehearsal`) — PASS:** **`8 / 8 OK`** (exit `0`) — see §3.2.
4. **Behavioural Live Gate Audit (`python3 -m security.release_gates --stage all --expect-blocked-stages stage_0_static_website,stage_1_public_intake,stage_2_competitive_race,stage_3_gpu_benchmarking,stage_4_optimiser_promotion`) — PASS (exit `0`):** confirmed all 5 stages remain `BLOCKED` (`fixture_mode=production`, `open_races_count=0`, `intake_paused=True`, `GPU default dispatch disabled=True`, `autonomous_production_promotion_allowed=False`, `independent_human_security_approvals=0`).
5. **Supply-Chain & SBOM Check (`python3 -m tools.sbom --check --include-site`) — PASS:** `lean=leanprover/lean4:v4.14.0 (bean_req=leanprover/lean4:v4.36.0), bean=0.5.3, cubeans=0.1.0a1, actions=7 eng pins + 22 site pins (0 unpinned), node=22.23.4, gpu=not_installed_or_disabled_cpu_pilot`.
6. **Live Host Sandbox Capability Probe (`security.sandbox.probe_sandbox_capabilities()`):** `bwrap=true`, `unshare=true`, `systemd_run_cgroup_v2=true`, `rlimit_cpu=true`, `rlimit_fsize=true`, `hard_network_isolation=true`, `hard_fs_isolation=true`, `hard_cgroup_limits=true`.

### 3.2 Offline 8-Scenario Rehearsal Results (`SYNTHETIC REHEARSAL FIXTURE — NOT REAL APPROVAL`)

> **Disclaimer:** Every row below ran offline in `security/release_rehearsal.py` using synthetic GitHub PR/review JSON and a temporary deterministic `dist.tar`. **Zero real GitHub approvals or live deployments occurred.**

| # | Scenario ID | Expected | Actual | Result | What Was Verified |
|---|---|---|---|---|---|
| 1 | `1_valid_synthetic_stage0_rehearsal` | `PASS` | `PASS` | **OK** | Valid 4-schema detached release bundle (`dist-manifest`, `artifact-evidence`, `test-evidence`, `release-decision`), real `snapshot.json` + deterministic `artifact.tar`, 2 distinct-org synthetic human reviews |
| 2 | `2_missing_github_approval` | `BLOCKED` | `BLOCKED` | **OK** | Empty `github_reviews` fails closed (`no_valid_github_human_approvals`) |
| 3 | `3_stale_commit_and_expired_decision` | `BLOCKED` | `BLOCKED` | **OK** | Stale `commit_id` and past `expires_utc` rejected |
| 4 | `4_inconsistent_eng_sha_snapshot_and_tampered_tar` | `BLOCKED` | `BLOCKED` | **OK** | Mismatched `eng_repo_commit_sha`, altered `snapshot.json`, and 1-byte tampered `artifact.tar` rejected |
| 5 | `5_self_approval_dispatcher_bot_ai_unauthorised` | `BLOCKED` | `BLOCKED` | **OK** | All 5 variants (`pr_author_self`, `dispatcher_self`, `bot_account`, `ai_agent_login`, `unauthorised_user`) rejected |
| 6 | `6_stale_or_failing_test_evidence` | `BLOCKED` | `BLOCKED` | **OK** | Failed check (`sbean_conformance_13_of_13=False`) and expired `test_evidence` rejected |
| 7 | `7_stage1_missing_cgroups_v2_isolation` | `BLOCKED` | `BLOCKED` | **OK** | Stage 1 fails closed without `dedicated_non_runner_host_cgroups_v2=True` |
| 8 | `8_stage4_missing_stage2_maturity_and_autonomous_promo_true` | `BLOCKED` | `BLOCKED` | **OK** | Stage 4 fails closed when Stage 2 maturity is missing and when `autonomous_production_promotion_allowed=True` |

---

## 4. Findings Register (Resolved & Open)

### 4.0 Resolved Findings (7 Total — Verified Closed)

| ID | Prior Severity | Finding | Resolution & Verification |
|---|---|---|---|
| **M-01** | MEDIUM | `security/instructions.py` field-name drift vs `agent-instruction-manifest.schema.json`. | **RESOLVED.** Exact 14-field canonical schema parity verified in `tests/test_zero_trust_controls.py` (Ed25519 + hybrid ML-DSA-65). |
| **M-02** | MEDIUM | New pure-stdlib security suites & SBOM check omitted from `open-algorithm-agents/.github/workflows/ci.yml`. | **RESOLVED.** `ci.yml` executes 19 pure-stdlib suites + `tools.sbom --check --no-include-site` + `security.release_gates --expect-blocked-stages`. |
| **M-04** | MEDIUM | Contiguous synthetic token literal in `security/release_gates.py` tripped `test_no_secrets_in_repositories`. | **RESOLVED.** Constructed dynamically in `_probe_privacy_sanitizer_behaviour()`; `test_security.py` passes cleanly. |
| **M-05** | MEDIUM | 3-way `rtz-release-decision-v1` field-name drift across schema, Python gate, and Node deploy gate. | **RESOLVED.** All four Draft 2020-12 schemas (`dist-manifest`, `artifact-evidence`, `test-evidence`, `release-decision`) enforced identically in Python & Node, verified on all 12 shared corpus cases (`test_cross_repo_release_integration.py` + `release-conformance.test.ts`). |
| **M-06** | MEDIUM | `security/release_gates.py::verify_github_approval_evidence()` ignored `CHANGES_REQUESTED`/`DISMISSED` revocations. | **RESOLVED.** Chronological latest-substantive-review tracking per `user.id` implemented and tested (corpus case 11). |
| **M-07** | MEDIUM | `deploy.yml` `artifact_tar_sha256` non-determinism & commit-SHA circularity. | **RESOLVED.** Split into immutable `release-candidate.yml` (deterministic GNU `tar --sort=name --mtime=UTC 1970-01-01 --owner=0 --group=0 --numeric-owner`, `artifact-evidence.json`, `release-candidate` artifact) + non-rebuilding `deploy.yml` consuming detached `rtz-release-decision-v1`. *(Remaining attestation-verification hardening tracked separately as **`M-08`** and **`L-08`**.)* |
| **L-07** | LOW | `docs/FEATURE_INVENTORY.json` `security-recovery-and-readiness.notes` said `Stage 0 CONDITIONAL`. | **RESOLVED.** Updated to `Stage 0 HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL; Stages 1-4 BLOCK`. |

### 4.1 Open Critical Findings
**None (0 Critical).**

### 4.2 Open High Findings (5 Total: `H-01`–`H-05`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **H-01** | **HIGH** | Stage 0 (human gate), Stages 1–4 | **Zero independent human security approvals & single-founder governance.** Both repos currently have `@Chokyotager` as sole `CODEOWNER`, `required_approving_review_count: 1`, `enforce_admins: false`, and **`0` independent human security approvals recorded** (only AI reviews `@security` and `@verifier`). | Stage 0 remains on **HOLD** until 2 distinct-org authorized human reviewers (distinct from PR author and workflow dispatcher) approve via authenticated GitHub PR review; Stages 1–4 remain **BLOCKED** until independent human maintainers join `CODEOWNERS` and `enforce_admins: true` + `required_approving_review_count: 2` are enabled. |
| **H-02** | **HIGH** | Stages 2, 3, 4 | **Upstream `bean-lang==0.5.3` `cbean` strict verification crash.** `bean_cbean.verify_cbean_strict` raises `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. | Fails closed safely (does not bypass verification), but blocks strict leaf verification for `cbean` submissions (`A01`, `M02`, and all 35 training families). **Remediation:** Pin upstream-fixed `bean-lang` release in `pyproject.toml` and `tools/sbom.py` before opening any `cbean` race. |
| **H-03** | **HIGH** | Stages 2, 3, 4 | **Unsigned genesis transparency checkpoint & absent external witnesses.** `transparency/checkpoints/latest.json` is an unsigned genesis record; no offline hardware-backed Ed25519 / ML-DSA-65 key ceremony or external witness mirroring has occurred. | Transparency log is not yet cryptographically anchored against repo-rewrite attacks. **Remediation:** Conduct offline key ceremony (keeping private keys out of git/CI), publish signed genesis checkpoint + root keyring, and configure ≥ 1 external witness before Stage 2. |
| **H-04** | **HIGH** | Stages 1, 2, 3, 4 | **No dedicated production non-runner `bwrap`+cgroups v2 verification host or isolated GPU operator hosts provisioned yet.** Although `security/sandbox.py` is implemented and passes live `bwrap`+`systemd-run` tests on the dev host, `verify_sbean_strict()` is not yet routed through `security/sandbox.py`, no production non-runner verification host is provisioned, and `bench.DEFAULT_DISPATCH_ENABLED = False` (0 isolated GPU hosts). | Untrusted public `.sbean` verification and live GPU benchmarking cannot safely run without dedicated isolated non-runner hosts. **Remediation:** Wire `verify_sbean_strict()` through `security/sandbox.py` with mandatory cgroups v2 on a dedicated non-runner verification host before Stage 1, and onboard ≥ 2 independent isolated GPU operator hosts before Stage 3. |
| **H-05** | **HIGH** | Stages 2, 3, 4 | **Zero races at Maturity Level ≥ 4.** Highest current family is `M03` at Level 3 (`FORMALISED`); `A01` full softmax/BF16/dQ/dK/dV and `M02` full training contracts are not yet formalised with frozen baselines and clean Lean axiom replay. | Opening a competitive race prematurely risks invalid records or unchecked backward paths (Stages 3–4 require full Stage 2 maturity). **Remediation:** Complete Level 4/5 specification, frozen baseline, independent reference, and clean Lean 4 axiom replay (`propext`, `Classical.choice`, `Quot.sound` only) before Stage 2. |

### 4.3 Open Medium Findings (2 Total: `M-03`, `M-08`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **M-03** | **MEDIUM** | Stage 0 (non-security / UX) | **`/join/` client JS bundle size (645 KB minified / ~44 KB gzip).** Importing full `src/data/snapshot.json` in `src/lib/sbean.ts` embeds the 144-family snapshot into `/join/` client JS (homepage unaffected at `245.9 KB / 500.0 KB` gzip-9). | Non-blocking for security, but ships unnecessary catalogue prose to `/join/`. **Remediation:** Extract a slim build-time `race-contracts-lite.json` map in a future cleanup. |
| **M-08** | **MEDIUM** | Stage 0+ (Deploy Gate) | **`deploy.yml` verifies GitHub attestations via REST API JSON substring search rather than cryptographic Sigstore/DSSE verification.** In `race-to-zero.github.io/.github/workflows/deploy.yml` (lines 222–245), `build` fetches `/repos/${repo}/attestations/sha256:${digest}` and base64-decodes `bundle.dsseEnvelope.payload`, checking `stmtText.includes(expected.commit_sha) && stmtText.includes(String(runId))` without cryptographically verifying the DSSE signature / Fulcio certificate / Rekor proof (e.g., via `gh attestation verify`) and without checking structured SLSA v1 predicate fields or pinning the signer workflow to `.github/workflows/release-candidate.yml`. | Trust rests solely on GitHub's authenticated REST API response rather than cryptographic Sigstore bundle verification, and any same-repo workflow with `attestations: write` emitting matching substrings would satisfy the check. **Remediation (before live Stage 0 deploy):** Run `gh attestation verify` pinning `--repo race-to-zero/race-to-zero.github.io --signer-workflow race-to-zero/race-to-zero.github.io/.github/workflows/release-candidate.yml` (plus exact structured SLSA predicate field verification for `commit_sha` and `candidate_run_id`). |

### 4.4 Open Low / Methodological / Informational Findings (9 Total: `L-01`–`L-06`, `L-08`–`L-10`)

| ID | Severity | Component | Finding & Honest Scope Caveat |
|---|---|---|---|
| **L-01** | **LOW** | `security/roles.py` | `RoleRegistry.revoke_role()` lacks a `revoked_by: ActorIdentity` parameter (unlike `grant_role()`). Add actor attribution and T5 check before any CLI/API exposure. |
| **L-02** | **LOW** | `security/fairness.py` | `FairQueueScheduler.enqueue()` does not cap `cost_units` standalone (relies on `ContributionFairnessGate`). Enforce a ceiling or `O(1)` deficit skip rounds. |
| **L-03** | **LOW** | `security/privacy.py` | `_PRIVATE_PATH_RE` redacts `/home/`, `/Users/`, `C:\Users\`, but not `/root/` or `/tmp/` traceback paths; `_IPV6_RE` can match colon-separated hex IDs. |
| **L-04** | **LOW** | `transparency/recovery.py` | `reconstruct_clean_state_after_recovery()` assumes callers verified chain hashes/checkpoints via `transparency.log`/`checkpoint`. |
| **L-05** | **LOW** | `optimisers/obean.py` | `_validate_safe_expr()` does not statically validate function argument arity prior to evaluation (runtime errors fail closed safely). |
| **L-06** | **METHODOLOGICAL (INFO)** | `search/expressiveness_bench.py` | **Honest benchmark methodology disclosure (`M03-1`):** Proposal count (`budget`) is matched across Tiers A–C and preprocessing time is included in `wall_seconds` (`t0` captured before pool construction). **However**, Tier B (`_candidate_pairs`) and Tier C (`_candidate_subsets_upto_k`) run **global frequency-ranked candidate-pool enumeration across all rows of `W` outside the proposal count**, with `70%` top-12 frequency-biased mutation sampling on `add` and descending subset-size ordering in Tier C. Measures **representation ceiling plus frequency-guided heuristic search over `W`**, NOT a pure unassisted random walk. |
| **L-08** | **LOW** | `race-to-zero.github.io/.github/workflows/deploy.yml` | In the `deploy` job (lines 429–445), pre-deploy `sha256sum` checks `.verified-bundle/.release-candidate/artifact.tar` (the original candidate tar) instead of `.pages-artifact/artifact.tar` (the `github-pages` artifact actually deployed by `actions/deploy-pages`). Although `attest` already verified `.pages-artifact/artifact.tar` 1-to-1 against `dist-manifest.json`, `deploy` should also verify `sha256sum .pages-artifact/artifact.tar` against `needs.attest.outputs.uploaded_pages_tar_sha256` directly before `deploy-pages`. |
| **L-09** | **LOW** | `security/sandbox.py` | (a) On hosts where `bwrap` succeeds without a user `systemd-run --user --scope` D-Bus session, `run_isolated_cpu_command(..., require_hard_isolation=True)` runs without cgroups v2 (`isolation_used["systemd_run_cgroup_v2"] == False`) unless callers enforce it or a `require_cgroup_v2=True` flag is added; (b) `_validate_extra_ro_bind()` uses `os.path.normpath` rather than `os.path.realpath` (a symlink outside `/home` pointing into `/home` would not match prefix checks). |
| **L-10** | **LOW** | `pipeline/network.py`, `pipeline/engine.py` | (a) `pipeline/network.py::verify_network_receipt()` hybrid branch checks `l_alg == op.algorithm` against one `public_key_pem`, so hybrid Ed25519+ML-DSA-65 network receipts fail closed until `VerificationOperator` stores a second PQ public key; (b) `pipeline/engine.py::AutonomousPipeline.revoke_discovery()` flags direct children (`parent_discovery_id == discovery_id`) rather than delegating to `transparency.recovery.find_dependent_discoveries()` for transitive multi-hop descendants. |

---

## 5. Top 5 Most Consequential Remaining Trust Assumptions

1. **GitHub Platform & Account Security (Single-Point Root of Trust during Stage 0–1):** GitHub is the only mandatory shared infrastructure. Compromise of maintainer accounts, 2FA/passkeys, or GitHub Pages environment would allow serving altered static files until detected by external witnesses. *Mitigation:* Hardware passkey/FIDO2 2FA, protected `main` (`enforce_admins: true` once a second human maintainer joins), detached `release-candidate.yml` + non-rebuilding `deploy.yml`, cryptographic `gh attestation verify` (`M-08`), and out-of-band signed instruction manifests.
2. **Lean 4 Kernel & Bean Compiler Lowering Trust Boundary:** Independent Lean 4.14.0 kernel replay eliminates trust in contributor search code and `beanc` compilation, **except** for: (a) Lean 4 kernel soundness, (b) faithful human-reviewed correspondence between each Lean specification and problem statement, and (c) the Lean `v4.36.0` vs `v4.14.0` gap & Bean lowering semantics. Compilation is never proof.
3. **Empirical GPU Benchmark Honesty Cannot Be Proved by Signatures Alone:** Asymmetric operator signatures prove *who* signed a payload and payload integrity — **never** that the elapsed GPU timing occurred honestly. *Mitigation:* Multi-org independent replication (`T2`/`T3`), hardware-config-keyed boards, held-out confirmation cases, calibration checks, strict separation from formal work records, and append-only revocation cascades.
4. **Host & Container Isolation for Future Untrusted Verification (Stages 1–3):** Invoking `beanc`, Lean 4, or CUDA compilers on untrusted submissions requires disposable, network-free, `bwrap` + cgroups v2 bounded sandboxes on dedicated non-runner hosts (`H-04`, `L-09`).
5. **Social & Governance Sybil Resistance:** Numeric GitHub user IDs and declared `org_id` deduplication prevent trivial self-approval and bot inflation, but cannot cryptographically prove two GitHub accounts belong to separate humans/organisations. *Mitigation:* Off-platform human vetting for `T2`–`T5`, zero privilege escalation from points/rank/volume, and public approval/revocation logs.

---

## 6. Founder-Only Launch Checklist & Final Recommendation

### Stage 0 Static Website — **HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL**
The static website content has **0 Critical and 0 High technical defects** (110/110 targeted Python tests OK, 44/44 Vitest OK, Playwright 18/18 OK, 8/8 offline rehearsal OK, 29/29 SHA-40 Action pins, `open_races == []`, `intake_paused == true`, all `AUTONOMOUS_*_ENABLED == False`). However, **`0` independent human security approvals are recorded today**, and **`M-08`** (`deploy.yml` cryptographic Sigstore verification) should be tightened before live deployment:

1. **Commit & push reviewed Wave 1–3 changes:** Commit and push to `main` on both repositories and verify green GitHub Actions CI (`0` unpinned Actions, `security.release_gates --expect-blocked-stages` passing).
2. **Tighten `deploy.yml` attestation verification (`M-08` & `L-08`):** Upgrade the attestation check in `deploy.yml` to run cryptographic `gh attestation verify` pinned to `release-candidate.yml` (plus structured SLSA fields) and verify `sha256sum .pages-artifact/artifact.tar` directly before `deploy-pages`.
3. **Immutable candidate build + 2 distinct-org human approvals (`H-01`):** Run `release-candidate.yml`, open a release PR carrying the detached `rtz-release-decision-v1` + `rtz-test-evidence-v1`, and obtain authenticated GitHub `APPROVED` reviews from **2 distinct-org authorised human reviewers** (distinct from PR author and dispatcher; AI review never counts).
4. **Founder-authorised manual Pages deploy & post-deploy check:** Confirm GitHub Pages source is **GitHub Actions**, manually dispatch non-rebuilding `deploy.yml`, confirm `open_races == []` and `intake_paused == true`, and verify live `/`, `/join.txt`, `/join.sh`, `/agent.txt`, and `/challenges/M03/v1/reference.sbean` bytes match the reviewed candidate.

### Stages 1–4 — **KEEP BLOCKED**
Keep public intake (`stage_1_public_intake`), competitive races (`stage_2_competitive_race`), GPU benchmarking (`stage_3_gpu_benchmarking`, `DEFAULT_DISPATCH_ENABLED = False`), optimiser promotion (`stage_4_optimiser_promotion`, `autonomous_production_promotion_allowed = False`), and autonomous data pipeline (`AUTONOMOUS_*_ENABLED = False`) strictly disabled until `H-01`–`H-05` are genuinely resolved and independently approved by humans.
