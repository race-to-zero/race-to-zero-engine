<!--
Copyright 2026 Race to Zero contributors
SPDX-License-Identifier: Apache-2.0
-->

# Race to Zero — Independent Security Readiness Assessment

- **Assessment date:** 2026-12-28 (UTC)
- **Assessor role:** Independent Security & Integrity Lead (`@security`) — read-only assurance review of Wave Z & Wave ZT controls (no self-approval; zero application code modifications during this review)
- **Repositories audited:**
  - `race-to-zero/open-algorithm-agents` (working tree on top of `5b60d2e`)
  - `race-to-zero/race-to-zero.github.io` (working tree on top of `871ca99`)
- **Scope:** Staged launch readiness across `stage_0_static_website` through `stage_4_optimiser_promotion`, auditing `security/{instructions,roles,fairness,privacy,release_gates}.py`, `transparency/recovery.py`, `tools/sbom.py`, `challenges/schemas/agent-instruction-manifest.schema.json`, CI/deploy workflows, and the Wave Z static website surface (`scripts/verify-dist.mjs`, `public/challenges/M03/v1/*.sbean`, `src/lib/sbean.ts`, `src/pages/agent.txt.ts`, `src/pages/races/[id]/agent.txt.ts`, `src/pages/optimisers/index.astro`, `src/components/PerformanceEvidenceCard.astro`, `src/components/VerificationDimensions.astro`).
- **Governance rule:** This assessment is an independent technical review, **not** founder launch authorisation. Only the founder (`@Chokyotager`) may authorise deployment or stage transitions, and any stage with a `BLOCK` verdict MUST remain disabled fail-closed.

---

## 1. Executive Summary & Per-Stage Verdicts

| Stage | Scope | Independent Verdict | Security Blockers (Critical / High) | Mandatory Conditions / Unresolved Blockers |
|---|---|---|---|---|
| **`stage_0_static_website`** | Public static website (`race-to-zero.github.io`), N03 onboarding, `/join/` local validator, `/races/` 144 draft catalogue, `/agent.txt`, `/optimisers/`, `/verify/`, reviewed M03 `.sbean` downloads — **zero open races, `intake_paused: true`** | **CONDITIONAL** *(eligible for founder-authorised deploy once conditions 1–3 below are checked off)* | **0 Critical, 0 High** on the static surface | 1. Clean commit & push of reviewed Wave Z / `#128` / `#132` changes to `main` (and fix `tests/test_search.py:922` Python 3.12.3 pure-stdlib CI parity caught in `#135`) with green GitHub Actions CI.<br>2. Confirm `sbean_conformance_13_of_13` (Vitest 24/24, verified in `#135`), Playwright 18/18 (`0` mobile overflow at `320px`/`390px`), and `verify-dist` PASS on the exact release commit.<br>3. Founder switches Pages source to **GitHub Actions**, manually dispatches `deploy.yml` with `confirm_release=true`, and verifies live `/`, `/join.txt`, and `/join.sh` bytes. |
| **`stage_1_public_intake`** | Public submission intake via GitHub Issues (bounded JSON / `.sbean`) | **BLOCK** | **1 High** (single-founder governance: 0/1 independent human reviewer; `enforce_admins: false`), **1 Medium** (`security/instructions.py` vs schema field-name mismatch) | Requires `intake_paused=false` review, ≥ 1 independent human reviewer, resolution of `instructions.py` schema drift, CI expansion to include all new security suites, and dedicated non-runner offline verification host for untrusted `.sbean` payloads. |
| **`stage_2_competitive_race`** | First open competitive race awarding formal work records (`A01`, `M02`, or `M03`) | **BLOCK** | **3 High** (0/2 distinct independent human reviewers; zero races at Maturity Level ≥ 4; unsigned genesis transparency checkpoint + upstream `bean-lang==0.5.3` `cbean` bug) | Requires ≥ 2 independent reviewers (distinct operator & org), target race at Maturity Level ≥ 4 with frozen baseline & clean Lean axiom replay, offline hardware-backed Ed25519 + ML-DSA-65 key ceremony & external transparency witnesses, cgroups v2 container sandbox for `verify_sbean_strict()`, and upstream `bean-lang` fix before opening any `cbean` race. |
| **`stage_3_gpu_benchmarking`** | Federated paired GPU benchmarking (`T1`–`T3`) | **BLOCK** | **3 High** (0/2 independent reviewers; `DEFAULT_DISPATCH_ENABLED = False`; zero isolated cgroups v2 non-runner GPU operator hosts or second independent operator) | Requires dedicated non-runner isolated GPU hosts (no public self-hosted GitHub Actions GPU runners), asymmetric operator keyring onboarding (`hmac-sha256` forbidden), tested emergency stop & budget ceilings, calibration verification, and explicit operator unlock. |
| **`stage_4_optimiser_promotion`** | Level 2 (`.obean` v1) optimiser research-archive promotion | **BLOCK** | **2 High** (0/2 distinct independent human reviewers; no founder sign-off) | Autonomous production promotion is **permanently forbidden** (`autonomous_production_promotion_allowed = False`). Research-archive-only promotion requires Stages 1–2 maturity, 2 distinct reviewers, and explicit founder approval. |

---

## 2. Verification & Evidence Executed (Read-Only)

All checks below were executed directly during this review without modifying repository code or git history:

### 2.1 Security & Integrity Automated Test Suites — **61 / 61 PASS**
Command:
```bash
/home/hilbert/miniconda3/envs/racetozero/bin/python3 -m unittest \
  tests/test_security.py \
  tests/test_security_invariants.py \
  tests/test_release_gates.py \
  tests/test_zero_trust_controls.py \
  tests/test_recovery.py \
  tests/test_sbom.py -v
```
Result: **`Ran 61 tests in 3.843s — OK`**
- `tests/test_security.py` (22 tests): `join.sh` strict single-literal POSIX `printf` template, `join.txt` byte equality, workflow YAML safety (`pull_request_target`/`issue_comment`/`self-hosted`/untrusted interpolation/SHA-40 pinning), secret scanning, `.sbean` / `.obean` / federated benchmark adversarial vectors.
- `tests/test_security_invariants.py` (15 tests): Invariants I1–I15 (no untrusted execution, no self-trusting instruction manifests, no point-based privilege escalation, separation of duties, fail-closed verification, asymmetric-only federated signatures, non-mutation recovery, no private data in public snapshots, zero autonomous production promotion).
- `tests/test_release_gates.py` (6 tests): Fail-closed gate evaluation for Stages 0–4, missing-check blocking, Critical/High finding blocking, and human-quorum deduplication.
- `tests/test_zero_trust_controls.py` (6 tests): `security/instructions.py`, `security/roles.py`, `security/fairness.py`, and `security/privacy.py` enforcement checks.
- `tests/test_recovery.py` (5 tests): 10-link provenance tracing, cycle-safe BFS dependent discovery traversal, append-only correction cascades, and deterministic state/leaderboard reconstruction.
- `tests/test_sbom.py` (7 tests): Deterministic CycloneDX 1.5 output, 40-char SHA action pinning verification across both repos, and Lean/Bean/Node toolchain inventory accuracy.

### 2.2 Supply-Chain & SBOM Verification — **PASS**
Command:
```bash
/home/hilbert/miniconda3/envs/racetozero/bin/python3 -m tools.sbom --check --include-site
```
Result:
```text
SBOM CHECK PASS: lean=leanprover/lean4:v4.14.0 (bean_req=leanprover/lean4:v4.36.0),
bean=0.5.3, cubeans=0.1.0a1, actions=7 eng pins + 9 site pins (0 unpinned),
node=22.23.4, gpu=not_installed_or_disabled_cpu_pilot
```
- **0 unpinned external GitHub Actions** across both repositories (7 pins in `open-algorithm-agents`, 9 pins in `race-to-zero.github.io`).
- CycloneDX 1.5 output is deterministic byte-for-byte (no random UUIDs or build timestamps).
- Lean version divergence (`v4.14.0` pinned checker vs `v4.36.0` required by `bean-lang==0.5.3`) is explicitly surfaced in the SBOM rather than hidden.

### 2.3 Mandatory Release-Gate Live Audit — **Fail-Closed Verified**
Command:
```bash
/home/hilbert/miniconda3/envs/racetozero/bin/python3 -m security.release_gates --stage all
```
Observed live posture:
- Public snapshot: `{'present': True, 'fixture_mode': 'production', 'open_races_count': 0, 'intake_paused': True}`
- `GPU default dispatch disabled: True`
- `Autonomous production optimiser promotion allowed: False`
- Stage 0 static structural checks: **5 / 5 passed** (`verify_dist_clean`, `zero_practice_routes`, `helpers_byte_identical`, `actions_all_sha_pinned`, `contract_drift_zero`).
- Stage 0 remaining checks: `sbean_conformance_13_of_13` intentionally reported `None` (missing) because `audit_current_repo_gates()` is a fast read-only audit that refuses to fabricate subprocess test passes; `independent_security_assurance_signoff` and `founder_launch_approval` remain strictly `False` until genuinely provided.
- Stages 1–4: All `BLOCKED` fail-closed as expected (`0/1` and `0/2` distinct independent human reviewers; `dedicated_non_runner_host_cgroups_v2=False`; `explicit_operator_gpu_unlock=False`).

### 2.4 Wave Z Static Website & Public `.sbean` Audit — **Clean (0 Critical / 0 High)**
- **`public/challenges/M03/v1/{reference.sbean, baseline.sbean, examples/candidate_48ops.sbean}`:** All 3 files independently verified with `python3 -m checkers.bean.sbean check` — `valid: true`, `bean_lang_checked: true`, `compilation_is_proof: false`, `proof_verified: false`, `within_limits: true` (`ast_node_count` 388–516 ≤ 2048, `loop_nesting_depth` 1 ≤ 4, `estimated_expanded_ops` 2304–3328 ≤ 8192).
- **Helper integrity & route hygiene:** `dist/join.txt` and `dist/join.sh` are **byte-identical** to `/data/RaceToZero/join.txt` and `/data/RaceToZero/join.sh`; `join.sh` matches the strict single-literal POSIX `printf` template; **0 `/practice/` routes** exist in `dist/`.
- **XSS / DOM sink audit (`race-to-zero.github.io/src/`):** Grepped all `set:html`, `innerHTML`, `outerHTML`, `document.write`, and `eval(` across `src/`. Only 3 occurrences exist — all `<script type="application/json" is:inline set:html={...}>` data islands (`src/pages/contributors/profile/index.astro`, `src/pages/leaderboard/index.astro`, `src/components/ResultsCharts.astro`), and **all 3 escape `<` as `\u003c`** (`.replace(/</g, '\\u003c')`), preventing `</script>` breakout injection.
- **Contract-driven validation & honest framing:**
  - `src/lib/sbean.ts` derives `requires_backward`, `accepted_kinds`, and `resource_limits` strictly from `src/data/snapshot.json` (zero hardcoded training-race lists) and enforces positive capsule key allowlists plus static resource-bounds analysis.
  - `src/pages/agent.txt.ts` and `src/pages/races/[id]/agent.txt.ts` serve `text/plain; charset=utf-8` with dynamic contract derivation, explicit `Compilation is NOT proof`, `Intake paused: true`, and full unpaid participation notice.
  - `src/components/PerformanceEvidenceCard.astro` displays the verbatim benchmark integrity disclaimer (*"An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred."*) and honest `T0 — GPU pending` empty state.
  - `src/components/VerificationDimensions.astro` displays 10 independent dimensions and explicitly never collapses them into a single `VERIFIED` badge.
  - `scripts/verify-dist.mjs` enforces forbidden extensions (`.zip`, `.lean`, `.olean`, `.bean`, `.gbean`, `.cbean`, `.pem`, `.key`, `.sk`, `.env`), restricts `.sbean` strictly to `dist/challenges/`, blocks `development_only` / `dev-fixtures` / preview leaks, enforces OFL font licences, verifies no-JS root N03 puzzle presence, and checks the 500 KB gzip-9 homepage budget (`245.9 KB / 500.0 KB` per latest build).

---

## 3. Severity-Categorized Findings

### Critical Findings
**None (0 Critical).**

### High Findings (All block Stages 1–4; NONE block Stage 0 static launch)

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **H-01** | **HIGH** | Stages 1, 2, 3, 4 | **Single-founder governance & zero independent reviewers.** Both repos currently have `@Chokyotager` as sole `CODEOWNER`, `required_approving_review_count: 1`, `enforce_admins: false`, and `0/2` distinct independent human reviewers. | Cannot satisfy two-person separation of duties for opening intake, activating races, onboarding GPU operators, or approving optimiser archives. **Remediation:** Onboard ≥ 1 independent reviewer before Stage 1 and ≥ 2 distinct-org reviewers before Stages 2–4; enable `enforce_admins: true` and `required_approving_review_count: 2` on protected branches once reviewers are active. |
| **H-02** | **HIGH** | Stages 2, 3 | **Upstream `bean-lang==0.5.3` `cbean` strict verification crash.** `bean_cbean.verify_cbean_strict` line 75 raises `AttributeError: 'MegaHybridVerifyResult' object has no attribute 'tile_strict_v1_passed'`. | Fails closed safely (does **not** bypass verification), but prevents strict leaf verification for `cbean` submissions (`A01`, `M02`, and all 35 training families). **Remediation:** Track upstream `bean-lang` fix, pin the patched version in `pyproject.toml` and `tools/sbom.py`, and re-run conformance + `test_security.py` before opening any `cbean` race. |
| **H-03** | **HIGH** | Stages 2, 3, 4 | **Unsigned genesis transparency checkpoint & absent external witnesses.** `transparency/checkpoints/latest.json` is an unsigned genesis record; no offline hardware-backed Ed25519 / ML-DSA-65 signing key ceremony or independent external witness mirroring has occurred. | Public transparency log integrity is not yet cryptographically anchored against repository-compromise rewrite attacks. **Remediation:** Conduct offline key ceremony (keeping private keys strictly outside git/CI), publish signed genesis checkpoint and root keyring, and configure ≥ 1 independent external witness before Stage 2. |
| **H-04** | **HIGH** | Stages 1, 2, 3 | **No dedicated cgroups v2 / network-free container sandbox yet for untrusted `.sbean` verification or GPU benchmarking.** Lean 4's multi-GB virtual address arena is incompatible with POSIX `RLIMIT_AS` / `RLIMIT_DATA` / `RLIMIT_NPROC`; GPU operator hosts are not yet provisioned (`DEFAULT_DISPATCH_ENABLED = False`). | Running `verify_sbean_strict()` on untrusted public submissions directly on a developer host or shared runner risks resource exhaustion (CPU/RAM DoS) and lacks network/filesystem isolation. **Remediation:** Deploy disposable network-free containers with cgroups v2 memory/CPU/PID ceilings on a dedicated non-runner verification host before Stage 1 public intake, and separate isolated approved GPU hosts before Stage 3. |
| **H-05** | **HIGH** | Stage 2 | **Zero races at Maturity Level ≥ 4.** Highest current family is `M03` at Level 3 (`FORMALISED`); `A01` full softmax/BF16/dQ/dK/dV and `M02` full training contracts are not yet formalised with frozen baselines and independent Lean axiom checks. | Opening a competitive race prematurely would risk invalid records or unverified backward paths. **Remediation:** Complete Level 4/5 specification, frozen baseline, independent reference, and clean Lean 4 axiom replay (`propext`, `Classical.choice`, `Quot.sound` only) for the pilot race before Stage 2. |

### Medium Findings

| ID | Severity | Affected Stages | Finding | Impact & Remediation |
|---|---|---|---|---|
| **M-01** | **MEDIUM** | Stage 1+ | **Schema vs implementation field-name drift for signed instruction manifests.** `challenges/schemas/agent-instruction-manifest.schema.json` (`additionalProperties: false`) requires `schema_version`, `manifest_id`, `issued_utc`, `instructions_sha256`, `forbidden_capabilities`, top-level `signature_scheme` & `key_id`, and `^https://` origin. `security/instructions.py::sign_instruction_manifest()` instead emits `manifest_version`, `created_utc`, `instruction_sha256`, `instruction_text`, nested `signature.{algorithm,key_id,payload_sha256,sig_b64}`, omits `manifest_id` & `forbidden_capabilities`, and permits `http://127.0.0.1` / `http://localhost`. | Fails closed if validated against the JSON schema (not an authentication bypass), but causes guaranteed interoperability failure once signed instruction manifests are published. **Remediation:** Unify `security/instructions.py` and `challenges/schemas/agent-instruction-manifest.schema.json` (and add a schema-conformance unit test in `tests/test_zero_trust_controls.py`) before Stage 1. |
| **M-02** | **MEDIUM** | Stage 0+ (CI hardening) | **New pure-stdlib security test suites not yet wired into `open-algorithm-agents/.github/workflows/ci.yml`.** `ci.yml` currently runs 6 explicit test files (`test_registry`, `test_search`, `test_bench`, `test_collaboration`, `test_comms`, `test_security`), omitting `test_security_invariants.py`, `test_release_gates.py`, `test_zero_trust_controls.py`, `test_recovery.py`, `test_sbom.py`, `test_bench_integrity.py`, and `python3 -m tools.sbom --check`. | Regressions in invariants I1–I15, release gates, recovery, zero-trust controls, or SBOM SHA-pin checks would not automatically fail PR CI unless run locally. **Remediation:** Add all pure-stdlib security/integrity test modules and `python3 -m tools.sbom --check --no-include-site` to `open-algorithm-agents/.github/workflows/ci.yml` on the next CI update (mandatory before Stage 1). |
| **M-03** | **MEDIUM** | Stage 0 (non-security / UX) | **`/join/` client JS bundle size (645 KB minified / ~44 KB gzip).** Importing full `src/data/snapshot.json` inside `src/lib/sbean.ts` embeds the 144-family snapshot into the `/join/` client bundle (homepage itself remains unaffected at `245.9 KB / 500.0 KB` gzip-9). | Does not breach homepage budget or security boundaries, but unnecessarily ships catalogue prose to `/join/` clients. **Remediation:** Extract a slim build-time `race-contracts-lite.json` map (race ID, `requires_backward`, `accepted_kinds`, `resource_limits`) for `src/lib/sbean.ts` in a future cleanup. |

### Low / Informational Findings

| ID | Severity | Component | Finding & Recommended Hardening |
|---|---|---|---|
| **L-01** | **LOW** | `security/roles.py` | `RoleRegistry.revoke_role()` does not require a `revoked_by: ActorIdentity` parameter (unlike `grant_role()`). Add actor attribution and T5 authorisation check on revocation if `RoleRegistry` is ever wired to a CLI/API. |
| **L-02** | **LOW** | `security/fairness.py` | `FairQueueScheduler.enqueue()` does not cap `cost_units` internally (relying on `ContributionFairnessGate.max_single_submission_units`), so calling `FairQueueScheduler` standalone with huge `cost_units` could loop many times in `dequeue_next()`. Enforce a ceiling or compute deficit skip rounds in `O(1)`. |
| **L-03** | **LOW** | `security/privacy.py` | `_PRIVATE_PATH_RE` redacts `/home/...`, `/Users/...`, and `C:\Users\...`, but not `/root/...` or `/tmp/...` paths if emitted in tracebacks; `_IPV6_RE` may match colon-separated hex identifiers. Expand path redaction and test against typical tracebacks before Stage 1. |
| **L-04** | **LOW** | `transparency/recovery.py` | `reconstruct_clean_state_after_recovery()` assumes callers have already verified chain hashes and checkpoint signatures via `transparency.log` / `transparency.checkpoint`. Document or optionally invoke `verify_chain()` as a fail-closed guard. |
| **L-05** | **LOW** | `optimisers/obean.py` | `_validate_safe_expr()` validates safe AST nodes and function allowlists but does not statically check argument arity prior to evaluation (runtime errors fail closed safely and consume budget). |
| **L-06** | **INFO** | `race-to-zero.github.io` | `#128` mobile horizontal overflow fixes on `/races/M03/` and `/optimisers/` plus `#132` founding-maxim additions were verified green by `@verifier` (`#135`: 18/18 Playwright E2E, `0` overflow at `320px`/`390px`, 24/24 Vitest, `245.9 KB / 500.0 KB` gzip-9). |

---

## 4. Top 5 Most Consequential Remaining Trust Assumptions

Even with all currently implemented safeguards active, the system rests on five core trust assumptions that must be explicitly understood by the founder and contributors:

1. **GitHub Platform & Founder Account Security (Single-Point Root of Trust during Stage 0–1):** GitHub is the only mandatory shared infrastructure. Compromise of the founder's GitHub account, 2FA/passkey, or GitHub Pages deployment environment would allow serving altered static pages or `join.txt`/`join.sh` until detected by external observers or transparency witnesses. *Mitigation:* Hardware passkey/FIDO2 2FA, branch protection with `enforce_admins: true` once a second maintainer joins, manual `workflow_dispatch` deploy gate, SLSA build provenance attestation (`attest-build-provenance`), and out-of-band signed instruction manifests.
2. **Lean 4 Kernel & Bean Compiler Lowering Trust Boundary:** Independent Lean 4.14.0 kernel replay eliminates trust in contributor search code and `beanc` compilation, **except** for: (a) soundness of the Lean 4 kernel itself, (b) faithful correspondence between each race's mathematical Lean specification and its intended problem statement (reviewed by humans), and (c) for `bean`/`cbean` paths, the Lean-v4.36.0-vs-v4.14.0 toolchain gap and Bean lowering semantics until fully bridged and verified. Compilation is never proof.
3. **Empirical GPU Benchmark Honesty Cannot Be Proved by Signatures Alone:** Asymmetric operator signatures prove *who* signed a payload and that the payload was not altered in transit — **never** that the elapsed GPU timing actually occurred honestly without hidden shortcuts, clock manipulation, or synthetic spoofing. *Mitigation:* Multi-organisation independent replication (`T2`/`T3`), hardware-config-keyed boards, held-out confirmation cases, calibration sanity checks, strict separation from formal work records, and public dispute/revocation cascades.
4. **Host & Container Isolation for Future Untrusted Verification (Stages 1–3):** Python static validators and resource analyzers drastically shrink the attack surface, but invoking `beanc`, Lean 4, or CUDA compilers on untrusted submissions still relies on OS-level isolation (disposable, network-free, cgroups v2 bounded containers on dedicated non-runner hosts) to contain parser bugs, compiler memory bombs, or kernel escapes.
5. **Social & Governance Sybil Resistance:** Numeric GitHub user IDs and declared `org_id` deduplication prevent trivial self-approval and multi-bot inflation, but cannot cryptographically prove that two separately registered GitHub accounts belong to genuinely independent humans/organisations. *Mitigation:* Explicit off-platform human vetting for `T2`–`T5` roles, zero privilege escalation from points/rank/volume, and transparent public audit logs of every approval and revocation.

---

## 5. Founder-Only Launch Checklist & Final Recommendation

### Stage 0 Static Website Launch — **CONDITIONAL PASS**
No Critical or High security defects exist in the Stage 0 static website surface. The founder may safely authorise Stage 0 publication **after verifying these 4 concrete items**:

1. **Verified local QA on current tree (`#135`):** `@verifier` has already confirmed **18/18 Playwright E2E PASS** (`0` overflow at `320px` and `390×844` across all routes), **24/24 Vitest PASS** (`sbean-conformance.test.ts` 13/13 corpus + 35 dynamic backward races), and **`verify-dist` PASS** (`245.9 KB / 500.0 KB` gzip-9, 326 files).
2. **Clean git state & green CI:** Fix `tests/test_search.py:922` (Python 3.12.3 pure-stdlib CI parity without `bean-lang`, per `#135`), commit and push the reviewed changes to both repositories (`open-algorithm-agents` and `race-to-zero.github.io`), and confirm GitHub Actions `CI` passes on `main`.
3. **GitHub Pages configuration & manual dispatch:** In `race-to-zero/race-to-zero.github.io` Settings → Pages, confirm source is **GitHub Actions** (not branch deploy), then manually run `Deploy static site to GitHub Pages` (`workflow_dispatch`) with `confirm_release=true`. Confirm `open_races == []` and `intake_paused == true`.
4. **Post-deploy verification:** Fetch live `https://race-to-zero.github.io/`, `/join.txt`, `/join.sh`, `/agent.txt`, and `/challenges/M03/v1/reference.sbean` and verify byte-exact equality with the reviewed repository copies.

### Stages 1–4 (Public Intake, Competitive Races, GPU Benchmarking, Optimiser Promotion) — **KEEP BLOCKED**
Keep all competitive intake, GPU dispatch (`DEFAULT_DISPATCH_ENABLED = False`), and optimiser promotion strictly closed until:
- **Before Stage 1:** Resolve **M-01** (`security/instructions.py` vs schema alignment), **M-02** (wire new security test suites + `tools.sbom --check` into `ci.yml`), onboard ≥ 1 independent human reviewer (**H-01**), and deploy a disposable network-free cgroups v2 verification host (**H-04**).
- **Before Stage 2:** Onboard ≥ 2 independent reviewers across distinct organisations (**H-01**), bring the first pilot race to Maturity Level ≥ 4 with clean Lean axiom replay (**H-05**), perform the offline Ed25519 + ML-DSA-65 genesis key ceremony with external witness mirroring (**H-03**), and pin an upstream-fixed `bean-lang` release before enabling any `cbean` race (**H-02**).
- **Before Stage 3:** Provision approved isolated non-runner GPU operator hosts (**H-04**), onboard asymmetric operator keys, verify emergency stop & daily ceilings, and maintain strict separation between `T0`–`T3` empirical timing and formal work records.
- **Before Stage 4:** Require Stage 2 maturity + 2 distinct reviewers + founder approval for research-archive-only promotion (autonomous production promotion remains permanently disabled).
