<!--
Copyright 2026 Race to Zero contributors
SPDX-License-Identifier: Apache-2.0
-->

# Race to Zero — Independent Security & Stage 2 Opening Assessment

- **Assessment date:** 2026-12-28 (UTC) — **Independent Stage 2 Opening Security Re-Audit (`#383`)**
- **Assessor role:** Independent AI Security & Integrity Review (`@security`) — implemented **zero** application, schema, workflow, or test fixes; read-only first-principles audit across all **3** repositories (no self-approval; zero code edits; zero git/DNS/GitHub Settings/`public/CNAME` mutations; zero live GPU/CUDA execution)
- **Audited repository revisions (explicit pre-push state):**
  - `race-to-zero/open-algorithm-agents`: `main` HEAD `bd81ba9` **+ uncommitted local Stage 2 working tree** (`transparency/keyring.json` = `transparency/keys/keyring.json` PQ hybrid public keyring, `challenges/provenance/licence_provenance.json` clean-room Apache-2.0 clearance for `N03 v2` & `O02 v1`, Level 4 promotion of `N03 v2` & `O02 v1`, `snapshots/public/snapshot.json` `3335098155...`, `tools/publish_verified_receipt.py` + `tests/test_publish_verified_receipt.py` + `.github/workflows/publish-competition-data.yml`, fixed `tests/test_cross_repo_release_integration.py`, `L-15a/b/c` fixes)
  - `race-to-zero/race-to-zero.github.io`: `main` HEAD `7120fc5` **+ uncommitted local Lane 4 working tree** (Stage 2 verifier parity in `scripts/verify-release-approval.mjs` incl. `M-10` fix + `.github/workflows/release-candidate.yml`, `M-03` `/join/` bundle slimming `656 KB -> 37.6 KB`, synced `src/data/snapshot.json` `3335098155...`, zero `public/CNAME`)
  - `race-to-zero/submissions`: `main` HEAD `f09be14` (`H-06` & `M-09` live & verified) **+ uncommitted local Lane 3 working tree** (`scripts/run_pr_verification.py`, hardened `.github/workflows/verify-and-publish.yml` with `H-07`/`H-08`/`L-16` fixes, `tests/test_screen_submission.py` `14/14`)
- **Cross-references:**
  - Living 6-column control matrix (with official 6-state classifications): [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md)
  - Authoritative governance, capabilities & launch docs: `security/{capabilities.json,approval_policy.json,reviewers.json,release_gates.py}`, [`docs/SECURITY_RELEASE_GATES.md`](SECURITY_RELEASE_GATES.md), [`docs/FOUNDER_LAUNCH_GUIDE.md`](FOUNDER_LAUNCH_GUIDE.md), [`docs/GOVERNANCE.md`](GOVERNANCE.md), [`docs/FEATURE_INVENTORY.json`](FEATURE_INVENTORY.json)
- **Governance & AI-vs-Human boundary:**
  - **Independent AI review (COMPLETED, `non_authoritative`):** `@security` independently audited code, schemas, policies, workflows, PQ public keys, and directly executed live cross-repo OpenSSL `3.6.5` hybrid round-trip probes + test suites across all 3 repositories.
  - **Human approvals recorded today (`0`):** **AI review NEVER counts as human approval (`human_verified: 0`, `independent_human_security_approvals: 0`, `human_legal_reviews: 0`).** `security/reviewers.json` lists ONLY real founder `@Chokyotager` (`39216971`, `roles: ["founder"]`) with `0` fabricated reviewers.
  - **Stage 0 website status:** Live at `https://racetozero.dev/` (`deploy.yml` run `52399152506`, PR `#3`, `artifact.tar` `8730b277...`).
  - **Stage 2 Opening Re-Audit Verdict (`#383`):** **PASS — `READY FOR EXPLICIT FOUNDER STAGE 2 AUTHORISATION` (under `bootstrap_founder_governed`)** for `N03 v2` & `O02 v1`! All **5** blockers caught in `#376` (`H-07`, `H-08`, `M-10`, `L-16`, and `test_cross_repo_release_integration.py:448`) are independently verified **RESOLVED**; `M03` & all 8 `gm` families remain strictly locked; Stages 3–4 remain `INTENTIONALLY DISABLED BY PRODUCT POLICY`!

---

## 1. Executive Summary — Official Stage 0–4 Readiness Verdicts

| Stage | Scope (`cpu_first_lean` + `bootstrap_founder_governed`) | Official Classification | Stage 2 Re-Audit Verdict & Conditions | Open Findings by ID (Reconciled with §4) | Human Approvals Recorded |
|---|---|---|---|---|---|
| **`stage_0_static_website`** | Static website (`https://racetozero.dev/` LIVE via `deploy.yml` `52399152506`, `30/30` Stage 0 corpus unchanged) | **`LIVE (DEPLOYED)`** *(graduating to `established_decentralised` `3-of-5`)* | **PASS** — All 30 Stage 0 corpus cases pass unchanged in Python & Node; `M-03`, `H-06`, `M-09`, `L-15a/b/c` all verified RESOLVED. | **0 Critical** · **1 High graduation item** (`H-01`) · **0 Medium** · **1 Low/Ops** (`L-12b` bump `ci.yml` site `ref:` on push) | Founder dispatched live Stage 0 (`independent_human_security_approvals: 0`) |
| **`stage_1_public_intake`** | Public CPU PR submission intake via `race-to-zero/submissions` (`screen-submission.yml` + `verify-and-publish.yml`) | **`READY FOR EXPLICIT FOUNDER AUTHORISATION`** *(under `bootstrap_founder_governed`)* | **PASS for bootstrap founder activation** — `H-06`, `M-09`, `H-08`, and `L-16` are all independently verified **RESOLVED** (`14/14` tests OK; Job 1 zero-secrets & no-PR-checkout; fork-PR attribution hijack closed; Job 2 pre-signing binding enforced). Graduation to `established_decentralised` requires `H-01` & `H-04` (dedicated non-runner host). | **0 Critical** · **0 High code blockers** (**2 High graduation items:** `H-01`, `H-04`) · **0 Medium** | **0** independent human security approvals (founder explicit activation required for `RTZ_STAGE_1_2_ENABLED`) |
| **`stage_2_competitive_race`** | Open CPU-verifiable competitive races (`N03 v2` & `O02 v1` clean-room Apache-2.0; **`M03` & all 8 `gm` families strictly CLOSED**) | **`READY FOR EXPLICIT FOUNDER AUTHORISATION`** *(under `bootstrap_founder_governed`; `N03 v2` & `O02 v1` ONLY)* | **PASS for bootstrap founder activation of `N03 v2` & `O02 v1`** — `H-07`, `H-08`, `M-10`, and `test_cross_repo_release_integration.py:448` are all independently verified **RESOLVED** (live cross-repo OpenSSL `3.6.5` hybrid PQ round-trip `run_pr_verification.py -> publish_verified_receipt.py` verified `appended` + `duplicate_noop`; `M03`/`gm` holds locked in Python & Node; `107/107` Lean axioms clean). Keep `M03` & 8 `gm` families closed (`H-05`) and `cbean` races closed (`H-02`). | **0 Critical** · **0 High code blockers for `N03 v2`/`O02 v1`** (**5 High external/graduation/other-family items:** `H-01`–`H-05`) · **0 Medium** · **1 Low/Ops** (`L-12b`) | **0** independent human security approvals (founder activation required in bootstrap; `3-of-5` in `established_decentralised`) |
| **`stage_3_gpu_benchmarking`** | Federated paired GPU benchmarking (`T1`–`T3`, deferred) | **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** | **BLOCKED BY POLICY** — `gpu_benchmarking: disabled_by_policy`, `DEFAULT_DISPATCH_ENABLED=False`, `official_gpu_benchmark_unlocked=False`. | **0 Critical** · **5 High** (`H-01`–`H-05`) · **0 Medium** · **1 Low** (`L-14`) | **0 / 2** distinct-org independent human reviewers |
| **`stage_4_optimiser_promotion`** | Autonomous production promotion of discovered `.obean` optimisers | **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** | **BLOCKED BY POLICY** — `autonomous_production_promotion_allowed === False`, `autonomous_optimiser_promotion: disabled_by_policy`. | **0 Critical** · **5 High** (`H-01`–`H-05`) · **0 Medium** | **0 / 2** distinct-org independent human reviewers |

> **Reconciliation summary:** Open findings total **0 Critical, 5 High (`H-01`–`H-05` — external graduation / upstream `bean-lang` / `gm` legal holds; `0` code blockers for Stage 2 `N03 v2` & `O02 v1`), 0 Medium, and 8 Low/Methodological/Ops (`L-01`–`L-06`, `L-12b`, `L-14`)**. All **33** previously closed findings/remediations (25 prior + `H-06`, `M-09`, `M-03`, `L-15a/b/c`, **`H-07`**, **`H-08`**, **`M-10`**, **`L-16`**) are independently verified **RESOLVED**.

---

## 2. Independent Verification Breakdown (Passed / Failed / Skipped)

| Suite / Command / Adversarial Probe | Passed | Failed | Skipped | Exact Evidence & Scope |
|---|---:|---:|---:|---|
| **Live Cross-Repo End-to-End PQ Hybrid Round-Trip (`submissions/scripts/run_pr_verification.py -> open-algorithm-agents/tools/publish_verified_receipt.py`, OpenSSL `3.6.5`)** | **ALL PASS** | **0** | **0** | Ephemeral `Ed25519` + `ML-DSA-65` keypair generated; `H-08` pre-signing mismatches (`pr_number`, `head_sha`, `verifier_sha`) rejected `3/3` BEFORE signing; signed receipt assumptions matched (`pr_number=77`, `pr_head_sha=...`, `strict_improvement=True`, `submission_id=...`); `verify_and_append_receipt()` returned `status="appended"` (`E-N03-v2-PR77`, `cost=208`) and idempotent `status="duplicate_noop"` on replay |
| **Cross-Repo, PQ Publish, Security & Release Gates Batch (`RTZ_REQUIRE_CROSS_REPO=1` + OpenSSL `3.6.5`: `test_cross_repo_release_integration`, `test_publish_verified_receipt`, `test_security`, `test_release_gates`)** | **43** | **0** | **0** | `Ran 43 tests in 9.891s — OK` (`30/30` Stage 0 corpus unchanged + Stage 2 open-snapshot parity + live OpenSSL `3.6.5` hybrid receipt tests) |
| **`race-to-zero/submissions` Screener & Verifier Suite (`tests/test_screen_submission.py`)** | **14** | **0** | **0** | `Ran 14 tests in 0.168s — OK` (incl. `H-06`, `M-09`, `H-07` 6-input contract, `H-08` PR resolution & pre-signing binding, `L-16` strict JSON & comment sanitization, live OpenSSL `3.6.5` hybrid sign/verify) |
| **Direct Probe — `H-08`, `M-10`, `L-16`, PQ Keyring SPKI & `M03`/`gm` Hold** | **ALL PASS** | **0** | **0** | `resolve_workflow_run_pr()` blocks attacker fork PR & fails closed on duplicate matches; `workflow_run:` has zero `branches:` filter; Node CLI `--check-open-races-licence` rejects versionless `[{"id":"N03","status":"open"}]` (`ERROR: uncleared_licence_in_open_races:["N03"]`), `M03 v1`, tampered `M03` clean-room bypass, `M01 v1`, `E08 v1`, and `N03 v1`; `L-16` rejects duplicate JSON keys & strips backticks/newlines (`<= 240` chars); PQ public keyring SPKI hashes `0cb5868e...` (`44 B`) & `747fbec3...` (`1974 B`) verified with `0` private keys; `61/61` SHA-40 pins across all 3 repos |

---

## 3. Control Classification Summary (Six Official States)

*(Full per-asset 6-column table is maintained in [`docs/SECURITY_ASSURANCE_MATRIX.md`](SECURITY_ASSURANCE_MATRIX.md).)*

| Control Area | Official Classification | Summary & Residual Gap |
|---|---|---|
| **Stage 0 Static Website (`https://racetozero.dev/`) & `M-03` Slim `/join/` Bundle** | **`Implemented and exercised`** *(LIVE)* | Deployed via `deploy.yml` `52399152506`; `30/30` Stage 0 corpus unchanged; `/join/` JS chunk `37.6 KB` (`-94.3%`). |
| **PQ Hybrid Public Keyring (`Ed25519` + `ML-DSA-65`) & `M03`/`gm` Licence Hold (`M-10` Resolved)** | **`Implemented and exercised`** | Zero private keys in repos; exact SPKI hashes verified with OpenSSL `3.6.5`; Python & Node reject `M03`/`gm` bypasses and versionless race entries identically. |
| **Stage 2 PR Verification & Cross-Repo Data Publisher (`verify-and-publish.yml`, `publish-competition-data.yml`, `publish_verified_receipt.py`)** | **`Implemented and exercised`** *(local/unit/round-trip; live GitHub dispatch awaits founder `RTZ_STAGE_1_2_ENABLED`)* | `H-06`, `M-09`, `H-07`, `H-08`, and `L-16` all RESOLVED; live cross-repo PQ round-trip verified; commits strictly to `events/`, `snapshots/`, `transparency/continuity_manifest.json`. |
| **Progressive Decentralisation (`bootstrap_founder_governed`), `107` Lean Theorems, `N03 v2` & `O02 v1`** | **`Implemented and exercised`** *(CI/local)* | `107/107` Lean axioms clean; `N03 v2` & `O02 v1` open & selected by `worker/selector.py`; `test_cross_repo_release_integration.py` green. |
| **Stages 3–4 (`gpu_benchmarking`, `autonomous_optimiser_promotion`)** | **`Simulated`** *(INTENTIONALLY DISABLED BY PRODUCT POLICY)* | `AUTONOMOUS_PIPELINE_ENABLED=False`, `DEFAULT_DISPATCH_ENABLED=False`, `autonomous_production_promotion_allowed=False`. |

---

## 4. Findings Register (First-Principles Reassessment)

### 4.0 Previously Closed Findings — Re-Verified From First Principles (33 / 33 Confirmed RESOLVED)

- **Newly Resolved in Stage 2 Re-Audit (`#383`, 4):**
  - **`H-07` (HIGH):** **CONFIRMED RESOLVED.** Extracted `tools/publish_verified_receipt.py` using real `verify_receipt_signature(receipt, keyring, "verifier")`, reading top-level receipt fields (`race_id`, `spec_version`, `discovery_id`, `accepted`, `cost`, `assumptions`), aligning all 6 canonical dispatch inputs (`pr_number`, `pr_head_sha`, `submission_id`, `race_id`, `spec_version`, `receipt_json_b64`) across both workflows, and idempotently appending verified events to `events/ledger.jsonl` before `tools.export_snapshot` (verified end-to-end with live OpenSSL `3.6.5`).
  - **`H-08` (HIGH):** **CONFIRMED RESOLVED.** Removed `branches: [main]` from `workflow_run:` in `submissions/verify-and-publish.yml`; added paginated `resolve_workflow_run_pr()` requiring unique match (`len == 1`) on `base.ref == "main"`, `head.sha`, `head.repo.full_name`, and `head.ref`; Job 2 passes `--expected-pr-number`, `--expected-head-sha`, `--expected-verifier-sha` into `run_pr_verification.py sign-receipt` and fails closed BEFORE signing on any mismatch.
  - **`M-10` (MEDIUM):** **CONFIRMED RESOLVED.** `race-to-zero.github.io/scripts/verify-release-approval.mjs:1132` now strictly requires `Number.isSafeInteger(oe.spec_version) && Number.isSafeInteger(cr.spec_version) && cr.spec_version === oe.spec_version` (verified rejecting bare `{"id":"N03","status":"open"}` via Node CLI).
  - **`L-16` (LOW):** **CONFIRMED RESOLVED.** Added `parse_strict_json_bytes()` and `sanitize_comment_text()` (`<= 240` chars, strips backticks/CR/LF/control chars) in `submissions/scripts/run_pr_verification.py` & `verify-and-publish.yml`.
- **Resolved Earlier in Stage 2 Prep (4):** `H-06`, `M-09`, `M-03`, `L-15a/b/c` — all confirmed RESOLVED.
- **Previously Closed (25/25 Remain RESOLVED):** `P0-RR`, `P1-KR`, `P1-FP`, `P1-SBX`, `P0-CW`, `P0-RV`, `P0-NULL`, `P0-SB`, `P0-TW`, `P1-JOIN`, `P1-DE`, `P1-TP`, `M-01`, `M-02`, `M-04`, `M-05`, `M-06`, `M-07`, `M-08`, `L-07`, `L-08`, `L-09`, `L-10`, `L-11`, `L-13`.

### 4.1 Open Critical Findings
**None (0 Critical).**

### 4.2 Open High Findings (5 Total: `H-01`–`H-05` — External Graduation, Upstream & `gm` Legal Holds; 0 Code Blockers for Stage 2 `N03 v2`/`O02 v1`)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **H-01** | **HIGH** | Graduation to `established_decentralised` (`3-of-5`); live branch protection | Single bootstrap steward (`@Chokyotager`, `39216971`, `0` independent `security_reviewer` entries) & live branch-protection gaps (`enforce_admins: false`, `required_signatures: false`, missing `Lean 4.14.0 formal verification` & `Cross-repo release integration` contexts in `open-algorithm-agents`). | Multi-org reviewers honestly deferred under `bootstrap_founder_governed`; mandatory for `established_decentralised` (`3-of-5` stewards) and Stages 3–4. |
| **H-02** | **HIGH** | Stages 2 (`cbean` races), 3, 4 | Upstream `bean-lang==0.5.3` `cbean` strict verification crash (`AttributeError`; local fixes `e599c88`/`ef63e77` not upstreamed). | Fails closed safely; does NOT block `N03 v2`/`O02 v1` `plan.json` races, blocks `cbean` races until upstreamed. |
| **H-03** | **HIGH** | Graduation to `established_decentralised`; Stages 2 (witnessing), 3, 4 | Unsigned genesis transparency checkpoint & continuity manifest (`provisioned_key_count: 2` CI verifier keys added, `0` offline continuity/steward signing keys, `0` provisioned external mirrors/C2SP witnesses). | Conduct offline hardware-backed continuity key ceremony & provision external mirrors/witnesses before `established_decentralised`. |
| **H-04** | **HIGH** | Graduation (`established_decentralised` dedicated CPU host); Stages 3–4 | No dedicated non-runner `bwrap`+cgroups v2 CPU verification host provisioned yet (`production_host_approved: False`; ephemeral GitHub-hosted runner isolation used in bootstrap; zero isolated GPU operator hosts for deferred Stage 3). | Ephemeral runner isolation verified for `bootstrap_founder_governed`; dedicated non-runner host required for `established_decentralised`. |
| **H-05** | **HIGH** | Stages 2 (`gm` races), 3, 4 | `8` `gm`-citing families (`L05`, `L06`, `M01`–`M06`, incl. `M03`) remain excluded pending qualified human legal review (`human_legal_reviews: 0`). | Keep all 8 `gm` families strictly CLOSED/DRAFT (`N03 v2` & `O02 v1` are clean-room Apache-2.0 with `gm_reciprocity_hold: false`). |

### 4.3 Open Medium Findings
**None (0 Medium).**

### 4.4 Open Low / Methodological / Operational Findings (8 Total: `L-01`–`L-06`, `L-12b`, `L-14`)

| ID | Severity | Component | Finding & Honest Scope Caveat |
|---|---|---|---|
| **L-01**–**L-06** | **LOW / INFO** | Prior tracked items | `L-01` (`roles.py` `revoked_by`), `L-02` (`fairness.py` standalone cap), `L-03` (`privacy.py` `/root`/`/tmp`), `L-04` (`recovery.py` caller assumption), `L-05` (`obean.py` static arity), `L-06` (`expressiveness_bench.py` heuristic caveat). |
| **L-12b** | **LOW (OPS)** | `open-algorithm-agents/.github/workflows/ci.yml` | Bump pinned website `ref:` (`lean-verification` & `cross-repo-integration`) to the new Stage 2 `race-to-zero.github.io` `main` SHA when pushing `open-algorithm-agents`. |
| **L-14** | **LOW (DEFENCE-IN-DEPTH)** | `bench/controller.py` & `bench/federation.py` | Legacy test defaults (`enforce_capability_policy=False`, `production_workload=False`); all 4 production entry points fail closed and `DEFAULT_DISPATCH_ENABLED=False`. |
| *(Note)* | **INFO** | `tools/publish_verified_receipt.py` | Optional future tightening: also cross-check `assumptions.get("submission_id") == sub_id` (all cryptographic identity/PR/head-SHA/cost bindings are already enforced). |
