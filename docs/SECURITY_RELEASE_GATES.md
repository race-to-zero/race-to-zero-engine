# Mandatory Security Release Gates (Stages 0–4)

> **Governing rule:** Security supersedes velocity, deadlines, convenience, performance, and feature completeness. Independent security assurance has authority to **BLOCK** any stage. Missing independent human review keeps affected functionality **disabled**.

Implemented in [`security/release_gates.py`](../security/release_gates.py) (pure Python stdlib, read-only live audit). Run:

```bash
python3 -m security.release_gates --stage all
python3 -m security.release_gates --stage stage_0_static_website --json
python3 -m security.release_gates --stage all \
  --expect-blocked-stages stage_0_static_website,stage_1_public_intake,stage_2_competitive_race,stage_3_gpu_benchmarking,stage_4_optimiser_promotion
```

## AI Review vs Human Security Approval

- **`ai_security_review`** (e.g., an independent AI audit such as `@security`) is valuable supporting evidence and is surfaced separately as `ai_security_review_status`.
- **AI review NEVER satisfies `independent_human_security_approval`.** Every stage (`stage_0_static_website` through `stage_4_optimiser_promotion`) requires an explicit human approver (`security_approver_is_human === True`, non-empty `security_approver_id`, distinct from `author_id`, `author_operator_id`, and `author_org_id`).
- Passing `--expect-blocked-stages <csv>` in CI causes `python3 -m security.release_gates` to exit `0` **only** when every listed stage genuinely returns `BLOCKED` (exiting `1` if any stage unexpectedly opens).

## Universal Hard Fail-Closed Invariants

Applied unconditionally to **every** stage (Stages 0–4):

1. **No self-approval (`self_approval_forbidden`):** `author_id`, `author_operator_id`, or `author_org_id` matching the security approver or any listed human reviewer blocks the gate unconditionally.
2. **No unresolved critical/high findings (`unresolved_critical_or_high_finding`):** Any finding with `severity` in `{"critical", "high"}` and `resolved != True` blocks the gate unconditionally.
3. **Independent human security approval required (`independent_human_security_approval_required`):** AI-only reviews or absent/non-human security approvers block **all** 5 stages (`decision="BLOCKED"`, `functionality_state="disabled"`).
4. **Independent human reviewers required (`independent_human_review_required`):** Stage 1 requires `>= 1` distinct human reviewer; Stages 2–4 require `>= 2` distinct human reviewers across ID, operator, and org.
4. **Fail closed on missing/unknown evidence:** Every required check must be explicitly `True`; missing, `None`, `False`, or non-boolean values block the stage.
5. **No autonomous production self-promotion (`autonomous_production_promotion_forbidden`):** Stage 4 requires `autonomous_production_promotion_allowed === False` unconditionally (research archive only).

## Stage Gate Matrix

| Stage | Scope | Required Checks | Independent Human Review |
|---|---|---|---|
| `stage_0_static_website` | Static public Pages site (read-only, practice-free) | `verify_dist_clean`, `zero_practice_routes`, `helpers_byte_identical`, `actions_all_sha_pinned`, `contract_drift_zero`, `sbean_conformance_13_of_13`, `independent_security_assurance_signoff`, `founder_launch_approval` | Non-self security assurance approver + founder launch approval |
| `stage_1_public_intake` | Public issue-form intake (human-reviewed) | All Stage 0 + `invariants_15_of_15`, `comms_safety_verified`, `privacy_sanitizer_enabled`, `fairness_caps_enabled`, `independent_human_reviewer`, `intake_paused_explicitly_reviewed` | `>= 1` distinct independent human reviewer (not author/org) |
| `stage_2_competitive_race` | Ranked competitive race opening | All Stage 1 + `maturity_level_4_plus`, `frozen_baseline_verified`, `lean_axioms_clean`, `two_independent_human_reviewers` | `>= 2` distinct independent human reviewers (distinct ID, operator, org) |
| `stage_3_gpu_benchmarking` | Isolated federated GPU benchmark dispatch | All Stage 2 + `dedicated_non_runner_host_cgroups_v2`, `asymmetric_keyring_no_hmac`, `calibration_and_emergency_stop_verified`, `explicit_operator_gpu_unlock` | `>= 2` distinct independent human reviewers + explicit operator unlock |
| `stage_4_optimiser_promotion` | Evolved optimiser promotion policy | `autonomous_production_promotion_allowed == False`, `research_archive_only`, `independent_security_assurance_signoff`, `two_independent_human_reviewers`, `founder_launch_approval` | `>= 2` distinct independent human reviewers + founder approval (research archive only) |

## Escalation & Disabled-By-Default Fallback

- Whenever any check fails, is missing, or lacks human sign-off, `evaluate_release_gate(...)` returns `status: "BLOCKED"`, `allowed: False`, and `functionality_state: "disabled"`.
- A fast read-only audit (`audit_current_repo_gates()`) **never fabricates** un-run test results (marks suite checks `None` so they remain blocked until verified evidence is supplied) and **never fabricates** human sign-offs (`False` today).
- **Current live posture:** `open_races == []`, `intake_paused == True`, `bench.DEFAULT_DISPATCH_ENABLED == False`, `autonomous_production_promotion_allowed == False`, so all privileged stages (`stage_0`–`stage_4`) remain `BLOCKED` pending genuine independent human reviews and launch approvals.

## Satisfying Each Stage Honestly

1. **Stage 0:** Run the clean build/dist/helper/drift/conformance checks, collect independent security assurance sign-off (`author != approver`), and record founder launch approval.
2. **Stage 1:** Keep `intake_paused: true` until Stage 0 passes plus 15/15 invariant tests, `comms/` safety verification, privacy sanitizer, fairness caps, and `>= 1` independent human reviewer explicitly reviewing intake reactivation.
3. **Stage 2:** Reach race maturity level `>= 4`, freeze and independently verify baseline costs and Lean axioms (no `sorry`/`native_decide`), and record `>= 2` distinct independent human reviewers.
4. **Stage 3:** Provision a dedicated non-CI host with cgroups v2 limits, distribute an asymmetric public keyring (`Ed25519` / `ML-DSA-65` / hybrid, zero HMAC), test calibration & local emergency stop, and record explicit operator GPU unlock.
5. **Stage 4:** Keep `autonomous_production_promotion_allowed = False` permanently. Promising evolved optimisers enter the research archive only and require independent human review plus founder approval before any experimental use.
