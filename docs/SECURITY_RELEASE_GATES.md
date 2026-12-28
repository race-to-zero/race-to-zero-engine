# Mandatory Security Release Gates (Stages 0–4)

> **Governing rule:** Security supersedes velocity, deadlines, convenience, performance, and feature completeness. Independent security assurance has authority to **BLOCK** any stage. Missing independent human review keeps affected functionality **disabled**.

Implemented in [`security/release_gates.py`](../security/release_gates.py) (pure Python 3.12+ stdlib, behavioural probes, zero `.is_file()` security shortcuts) with offline rehearsal in [`security/release_rehearsal.py`](../security/release_rehearsal.py).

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

## AI Review vs Human Security Approval

- **`ai_security_review`** (e.g., an independent AI review such as `@security`) is surfaced separately as `ai_security_review_status` as supporting evidence only.
- **AI review NEVER satisfies `independent_human_security_approval`.** Every stage (`stage_0`–`stage_4`) requires an explicit human approver (`user.type == "User"`, no `[bot]` or AI login markers, `is_human === True`, distinct `user_id`, `operator_id`, and `org_id` from the PR author and dispatcher).

## Reconciled Stage Gate Matrix (1-to-1 with `security/release_gates.py`)

| Stage | Required Checks (cumulative) | Human Approval Requirement |
|---|---|---|
| `stage_0_static_website` | `verify_dist_clean`, `zero_practice_routes`, `helpers_byte_identical`, `actions_all_sha_pinned`, `contract_drift_zero`, `sbean_conformance_13_of_13`, `artifact_digest_bound_and_attested`, `independent_human_security_approval`, `founder_launch_approval` | Authorized `security_approver` + `founder` `APPROVED` reviews on exact `site_repo_commit_sha` |
| `stage_1_public_intake` | All Stage 0 + `invariants_15_of_15`, `comms_safety_behaviour_verified`, `privacy_sanitizer_behaviour_verified`, `fairness_caps_behaviour_verified`, `instruction_manifest_schema_aligned`, `dedicated_non_runner_host_cgroups_v2`, `intake_paused_explicitly_reviewed`, `independent_human_reviewer` | Stage 0 + `>= 1` distinct independent human reviewer |
| `stage_2_competitive_race` | All Stage 1 + `maturity_level_4_plus`, `frozen_baseline_verified`, `lean_axioms_clean`, `signed_transparency_checkpoint_and_witness`, `upstream_cbean_strict_verified_or_not_cbean`, `two_independent_human_reviewers` | Stage 1 + `>= 2` distinct independent human reviewers (distinct `user_id` & `org_id`) |
| `stage_3_gpu_benchmarking` | All Stage 2 + `dedicated_non_runner_gpu_hosts_isolated`, `asymmetric_keyring_no_hmac`, `calibration_and_emergency_stop_verified`, `explicit_operator_gpu_unlock` | Stage 2 + explicit operator GPU unlock |
| `stage_4_optimiser_promotion` | **Full Stage 2 (Stages 0–2 maturity)** + `research_archive_only` + hard invariant `autonomous_production_promotion_allowed === False` | Stage 2 + `founder_launch_approval` (autonomous production promotion unconditionally `BLOCKED`) |

## Behavioural Probes & Evidence Schemas

- **`_probe_comms_safety_behaviour()`**: exercises `comms.sanitizer.format_message` + `comms.bridge.WorkerInputGate` against synthetic ANSI/BiDi/tag/prompt-injection input and verifies neutralization, nonce framing, and fail-closed rejection.
- **`_probe_privacy_sanitizer_behaviour()`**: exercises `security.privacy.find_privacy_violations` + `sanitize_for_publication` against synthetic token, `/home/...`, IP, serial, and PEM markers and verifies zero residual violations.
- **`_probe_fairness_caps_behaviour()`**: exercises `security.fairness.ContributionFairnessGate` confirming duplicate, over-cost, and over-window rejections.
- **`_probe_contract_drift_behaviour()`**: verifies `challenges/contracts/races.json` (35 `requires_backward` families) matches `checkers.bean.sbean.get_training_races_requiring_bwd()`, zero hardcoded `TRAINING_RACES_REQUIRING_BWD` literals in `sbean.py`, matching `snapshot.json` SHA-256 across repos, and zero hardcoded `A01|M02` / `SBEAN_TRAINING_RACES` literals in website `agent.txt.ts` / `src/lib/sbean.ts`.
- **`rtz-release-decision-v1`**: binds `pr_number`, `site_repo`, `eng_repo_commit_sha`, `site_repo_commit_sha`, `snapshot_sha256`, `dist_manifest_sha256`, `artifact_tar_sha256`, `test_evidence_sha256`, `created_utc`, `expires_utc`, `findings`, `autonomous_production_promotion_allowed`, and `authorized_human_reviewers`.
- **`rtz-test-evidence-v1`**: binds `eng_repo_commit_sha`, `site_repo_commit_sha`, `snapshot_sha256`, `generated_utc`, `expires_utc`, and explicit boolean `checks`. All digests are recomputed directly from raw bytes / canonical JSON by `evaluate_release_readiness(...)`.

## Universal Fail-Closed Invariants

1. `self_approval_forbidden` — PR author, dispatcher, same operator, or same org cannot approve.
2. `unresolved_critical_or_high_finding` — unresolved `critical`/`high` findings block every stage.
3. `independent_human_security_approval_required` — AI review alone never passes any stage.
4. `autonomous_production_promotion_forbidden` — Stage 4 blocks unconditionally unless `autonomous_production_promotion_allowed === False`.
5. **Current live posture:** `independent_human_security_approvals = 0`, `open_races = []`, `intake_paused = True`, `bench.DEFAULT_DISPATCH_ENABLED = False`, so Stages 0–4 remain `BLOCKED` today.
