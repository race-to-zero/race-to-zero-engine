# Mandatory Security Release Gates (Stages 0–4)

> **Governing rule:** Security supersedes velocity, deadlines, convenience, performance, and feature completeness. Independent security assurance has authority to **BLOCK** any stage. Missing independent human review keeps affected functionality **disabled**.

Implemented in [`security/release_gates.py`](../security/release_gates.py) (pure Python 3.12+ stdlib, behavioural probes, zero `.is_file()` security shortcuts) reading the single authoritative [`security/capabilities.json`](../security/capabilities.json) (`rtz-capabilities-v1`, `launch_profile: "cpu_first_lean"`, `gpu_required: false`, `autonomous_production_promotion_allowed: false`), with offline rehearsal in [`security/release_rehearsal.py`](../security/release_rehearsal.py).

> **Race to Zero currently focuses on CPU-based discovery and Lean-verified improvements. No GPU is required.** · **GPU benchmarking is planned for a future release.** · **Discover and compare new optimisers. Production promotion is currently disabled.**

## CLI Usage

```bash
# Default CI blocked-enforcement audit
python3 -m security.release_gates --stage all \
  --expect-blocked-stages stage_0_static_website,stage_1_public_intake,stage_2_competitive_race,stage_3_gpu_benchmarking,stage_4_optimiser_promotion

# Cross-repo release-readiness verification (exits 0 ONLY on PASS, 1 on BLOCKED)
python3 -m security.release_gates --mode evaluate-release --stage stage_0_static_website \
  --decision decision.json --pr pr.json --reviews reviews.json \
  --test-evidence test_evidence.json --artifact-manifest artifact_manifest.json \
  --snapshot snapshots/public/snapshot.json --artifact-tar dist.tar \
  --dispatcher <login> --json

# Offline 8-scenario synthetic rehearsal (zero network / zero real approvals)
python3 -m security.release_rehearsal
```

## Progressive Decentralisation (`bootstrap_founder_governed` → `established_decentralised`)

- **`governance_mode: "bootstrap_founder_governed"` (active now):** accountable founder `@Chokyotager` (`github_user_id: 39216971`), with `@riatzukiza` (`github_user_id: 10676925`) appointed via governed PR `#1` as the first independent human `security_reviewer` (written consent, MFA enabled, zero `MERLIN` approval authority, and no agent self-approval attested on `2027-01-01T02:20:11Z` at `engine#1#issuecomment-8270995991`; affiliation not separately stated; active under bootstrap_founder_governed following founder authorisation and written reviewer consent; AI review is never human approval). Residual bootstrap trust assumptions remain disclosed publicly until `established_decentralised` (`3-of-5` steward quorum) criteria are satisfied.
- **Three-pillar prerequisite separation (`security/approval_policy.json`, `security/release_gates.py`):**
  - **Pillar A — `technical_security_prerequisites` (MANDATORY in both modes):** formal verification & Lean axiom audit, contract binding & independent cost recomputation, declarative-only submissions (zero contributor code), resource bounds & ephemeral runner `bwrap`/rlimit isolation (CPU-only declarative verification satisfies isolation during bootstrap), zero secrets in verification job & zero untrusted PR checkout, least-privilege verify/publish separation, immutable PR head SHA + candidate digest binding, authenticated receipts & append-only records, deterministic scoring & anti-gaming protections, emergency pause & recovery.
  - **Pillar B — `scientific_verification_prerequisites` (MANDATORY in both modes):** `maturity_level >= 4`, frozen baseline & reference verified, independent cost checker, negative/boundary tests, clean Lean axioms, clean-room Apache-2.0 or cleared licence provenance, strict improvement vs incumbent.
  - **Pillar C — `organisational_maturity_prerequisites` (DEFERRED under `bootstrap_founder_governed`, ENFORCED under `established_decentralised`):** `independent_human_security_approval`, `independent_human_reviewer`, `two_independent_human_reviewers`, `dedicated_non_runner_host_cgroups_v2`, third-party C2SP witnesses, independent external mirrors, and founder-disappearance succession infrastructure. Never faked as passed (`independent_human_security_approval_verified: false`, `independent_human_security_approvals: 0`).
- **`stage_3_gpu_benchmarking` and `stage_4_optimiser_promotion`** remain **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** in both governance modes.
- **Graduation to `established_decentralised`:** requires explicit steward sign-off meeting all `3-of-5` criteria (`auto_grant_from_points_or_volume: false`).

## AI Review vs Human Security Approval

- **`ai_security_review`** (e.g., an independent AI review such as `@security`) is surfaced separately as `ai_security_review_status` (`non_authoritative_separate_from_human_approval`) as supporting evidence only.
- **AI review NEVER satisfies `independent_human_security_approval`.**
- Under paused, empty **`stage_0_static_website`** (`bootstrap_founder_only` / `sole_founder_dispatch_and_commit`), `independent_security_approval_required_for_current_scope` is **`false`** while **`independent_security_approval_required_for_protected_future_scopes`** stays **`true`** — verification honestly reports `founder_authorization_verified=true` alongside `independent_human_security_approval_verified=false`, `independent_human_security_approvals=0`, and `multi_maintainer_quorum_verified=false`.
- Every protected future stage (`stage_1`–`stage_4`) requires explicit human approvers (`user.type == "User"`, no `[bot]` or AI login markers, `is_human === True`, distinct `user_id`, `operator_id`, and `org_id` from the PR author and dispatcher).

## Reconciled Stage Gate Matrix (1-to-1 with `security/release_gates.py` & `security/capabilities.json`)

| Stage | Current Verdict (`release_gates.py`) | Policy / GPU | Required Checks (cumulative) | Human Approval Requirement |
|---|---|---|---|---|
| `stage_0_static_website` | **`READY FOR EXPLICIT FOUNDER AUTHORISATION`** *(paused & empty; software prerequisites satisfied `True`)* | `policy_disabled=False`, `gpu_required=False` | `verify_dist_clean`, `zero_practice_routes`, `helpers_byte_identical`, `actions_all_sha_pinned`, `contract_drift_zero`, `sbean_conformance_13_of_13`, `artifact_digest_bound_and_attested`, `founder_authorization_verified` (`bootstrap_founder_only`) | Founder `@Chokyotager` (`39216971`) `sole_founder_dispatch_and_commit` (`B != A` + `expected_artifact_tar_sha256`); `independent_security_approval_required_for_current_scope: false`. Graduates to `bootstrap_founder_plus_security` → `multi_maintainer_quorum` |
| `stage_1_public_intake` | **`BLOCKED BY EXTERNAL PREREQUISITES`** *(CPU-only)* | `policy_disabled=False`, `gpu_required=False` | All Stage 0 + `invariants_15_of_15`, `comms_safety_behaviour_verified`, `privacy_sanitizer_behaviour_verified`, `fairness_caps_behaviour_verified`, `instruction_manifest_schema_aligned`, `dedicated_non_runner_host_cgroups_v2`, `intake_paused_explicitly_reviewed`, `independent_human_reviewer` | Stage 0 + `>= 1` distinct independent human reviewer (`0/1` today) |
| `stage_2_competitive_race` | **`BLOCKED BY IMPLEMENTATION AND EXTERNAL PREREQUISITES`** *(CPU-only)* | `policy_disabled=False`, `gpu_required=False` | All Stage 1 + `maturity_level_4_plus`, `frozen_baseline_verified`, `lean_axioms_clean`, `signed_transparency_checkpoint_and_witness`, `upstream_cbean_strict_verified_or_not_cbean`, `two_independent_human_reviewers` | Stage 1 + `>= 2` distinct independent human reviewers (`0/2` today; distinct `user_id` & `org_id`) |
| `stage_3_gpu_benchmarking` | **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** *(deferred future release)* | `policy_disabled=True`, `gpu_required=True` | All Stage 2 + `dedicated_non_runner_gpu_hosts_isolated`, `asymmetric_keyring_no_hmac`, `calibration_and_emergency_stop_verified`, `explicit_operator_gpu_unlock` | Stage 2 + explicit operator GPU unlock (disabled by `capabilities.json` & `approval_policy.json`) |
| `stage_4_optimiser_promotion` | **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** *(deferred; research archive only)* | `policy_disabled=True`, `gpu_required=False` | **Full Stage 2 (Stages 0–2 maturity)** + `research_archive_only` + hard invariant `autonomous_production_promotion_allowed === False` | Stage 2 + `founder_launch_approval` (autonomous production promotion unconditionally `BLOCKED`) |

### Stage 0 readiness breakdown & 5-state `evidence_states` (live output)

`security/release_gates.py` classifies every audit check into **five strictly distinct `evidence_states`** — never collapsing absent, failed, unavailable, or pending checks into `passed`:

| State | Meaning | Current live count |
|---|---|---:|
| **`passed`** | Behaviourally verified `True` (`14` local Stage 0 prerequisites + `asymmetric_keyring_no_hmac` + `research_archive_only`) | `16` |
| **`failed`** | Explicit `False` on a check that is not a pending release control | `0` |
| **`missing`** | Check key absent or unexpected non-boolean/non-`None` value | `0` |
| **`unavailable`** | Probe returned `None` (e.g., missing snapshot or unmeasurable evidence) | `0` |
| **`pending`** | Release/external approvals and future-stage controls not yet executed | `18` |

**Strict 14-prerequisite `software_prerequisites_satisfied`:** `stage_0_local_prereqs` requires **all 14** keys to be strictly `True`: `verify_dist_clean`, `zero_practice_routes`, `helpers_byte_identical`, `actions_all_sha_pinned`, `contract_drift_zero`, `comms_safety_behaviour_verified`, `privacy_sanitizer_behaviour_verified`, `fairness_caps_behaviour_verified`, `capabilities_runtime_consistent`, `gpu_default_dispatch_disabled`, `autonomous_pipeline_disabled`, `approval_policy_valid`, `reviewer_registry_valid`, and `snapshot_paused_and_empty`.

- **Any `False` prerequisite** → Stage 0 immediately becomes **`BLOCKED BY IMPLEMENTATION`**.
- **Any `None` (unavailable) prerequisite** → Stage 0 immediately becomes **`BLOCKED BY UNAVAILABLE EVIDENCE`** (unavailable checks are never treated as verified).
- Only when all 14 pass under paused/empty `bootstrap_founder_only` does Stage 0 report **`READY FOR EXPLICIT FOUNDER AUTHORISATION`**:
  - `software_prerequisites_satisfied`: **`True`**
  - `founder_authorisation_pending`: **`True`**
  - `candidate_artifact_not_yet_generated`: **`True`**
  - `live_provenance_not_yet_verified`: **`True`**
  - `external_configuration_pending`: **`True`**
  - `independent_human_security_approval_required_for_current_scope`: **`False`** *(paused/empty `bootstrap_founder_only` only)*
  - `independent_human_security_approval_required_for_protected_future_scopes`: **`True`**

### 4-state `sandbox_assurance`

`security/release_gates.py` reports four distinct sandbox dimensions instead of a single boolean (host OS primitives never certify a production verification host):

| Field | Current live value | Meaning |
|---|---|---|
| **`sandbox_implementation_present`** | `true` | `security/sandbox.py` implementation is present |
| **`sandbox_unit_tests_passed`** | `null` | Not executed inside the static gate audit (`unit_tests_passed` is never assumed `true`) |
| **`live_isolation_demonstrated`** | `true` *(basis: `os_primitives_live_probe`)* | Host OS exposes `bwrap`, `unshare`, `systemd-run` cgroups v2, `rlimit_cpu`, `rlimit_fsize` (`live_isolation_test_passed: null`) |
| **`production_host_approved`** | **`false`** | Dedicated non-runner verification host, resource limits, network/filesystem isolation, and process cleanup remain unverified on production hosts |

## Behavioural Probes & Evidence Schemas

- **`_probe_comms_safety_behaviour()`**: exercises `comms.sanitizer.format_message` + `comms.bridge.WorkerInputGate` against synthetic ANSI/BiDi/tag/prompt-injection input and verifies neutralization, nonce framing, and fail-closed rejection.
- **`_probe_privacy_sanitizer_behaviour()`**: exercises `security.privacy.find_privacy_violations` + `sanitize_for_publication` against synthetic token, `/home/...`, IP, serial, and PEM markers and verifies zero residual violations.
- **`_probe_fairness_caps_behaviour()`**: exercises `security.fairness.ContributionFairnessGate` confirming duplicate, over-cost, and over-window rejections.
- **`_probe_contract_drift_behaviour()`**: verifies `challenges/contracts/races.json` (36 `requires_backward` families) matches `checkers.bean.sbean.get_training_races_requiring_bwd()`, zero hardcoded `TRAINING_RACES_REQUIRING_BWD` literals in `sbean.py`, matching `snapshot.json` SHA-256 across repos, and zero hardcoded `A01|M02` / `SBEAN_TRAINING_RACES` literals in website `agent.txt.ts` / `src/lib/sbean.ts`.
- **`rtz-release-decision-v1`**: binds `pr_number`, `site_repo`, `eng_repo_commit_sha`, `site_repo_commit_sha`, `snapshot_sha256`, `dist_manifest_sha256`, `artifact_tar_sha256`, `test_evidence_sha256`, `created_utc`, `expires_utc`, `findings`, `autonomous_production_promotion_allowed`, and `authorized_human_reviewers`.
- **`rtz-test-evidence-v1`**: binds `eng_repo_commit_sha`, `site_repo_commit_sha`, `snapshot_sha256`, `generated_utc`, `expires_utc`, and explicit boolean `checks`. All digests are recomputed directly from raw bytes / canonical JSON by `evaluate_release_readiness(...)`.

## Universal Fail-Closed Invariants

1. `self_approval_forbidden` — PR author, dispatcher, same operator, or same org cannot approve.
2. `unresolved_critical_or_high_finding` — unresolved `critical`/`high` findings block every stage.
3. `independent_human_security_approval_required` — AI review alone never passes any stage.
4. `autonomous_production_promotion_forbidden` — Stage 4 blocks unconditionally unless `autonomous_production_promotion_allowed === False`.
5. **Current live posture:** `launch_profile = "cpu_first_lean"`, `independent_human_security_approvals = 0`, `open_races = []`, `intake_paused = True`, `bench.DEFAULT_DISPATCH_ENABLED = False`, `gpu_benchmarking = "disabled_by_policy"`, `autonomous_optimiser_promotion = "disabled_by_policy"`. All 5 stages remain `BLOCKED` from automatic activation today (`stage_0_static_website`: `READY FOR EXPLICIT FOUNDER AUTHORISATION`; `stage_1_public_intake`: `BLOCKED BY EXTERNAL PREREQUISITES`; `stage_2_competitive_race`: `BLOCKED BY IMPLEMENTATION AND EXTERNAL PREREQUISITES`; `stage_3_gpu_benchmarking` & `stage_4_optimiser_promotion`: `INTENTIONALLY DISABLED BY PRODUCT POLICY`).
