# Succession Plan & Multi-Steward Governance

> **Succession never bypasses formal scientific verification.** Changing who steers the repositories never weakens Lean 4 replay, axiom audits, contract hashes, or release gates.

---

## 1. Target stewardship model (vs honest bootstrap state)

| Property | Target steady state | Current bootstrap state *(honest)* |
|---|---|---|
| Independent human stewards | **3** stewards | **1** (`@Chokyotager`, `github_user_id: 39216971`, `org_id: "race-to-zero-founder"`) |
| Approval quorum | **2-of-3** quorum (`self_approval_allowed: false`, `allow_self_appointment: false`) | `bootstrap_founder_only` for initial `stage_0_static_website` only (paused, `open_races=[]`, `A != B`, graduates to `multi_maintainer_quorum`; see `security/approval_policy.json` / `docs/GOVERNANCE.md`); `0` independent security reviewers |
| Distinct org owners | **`>= 2`** distinct orgs / GitHub org owners | **`1`** (`race-to-zero-founder`) |
| Institutional & operator diversity | Distinct institutional affiliations & `operator_id` values | `op-founder-chokyotager` only |
| Account protection | Hardware FIDO2 MFA + offline recovery codes on every steward account | Org admin action pending (`docs/PROJECT_CONTINUITY.md`) |
| Production signing keys | Offline `hybrid-ed25519-ml-dsa-65` (`provisioned_key_count >= 2`) | `provisioned_key_count: 0` (`unsigned_genesis`) |

### Separated steward roles

No single individual should combine all five roles:

1. **`security_reviewer`** — independently reviews security boundaries, threat models, release evidence, and trusted-path PRs (may unilaterally suspend subsystems).
2. **`maintainer`** — reviews challenge contracts, Lean checkers, and core code PRs under quorum.
3. **`release_operator`** — triggers manual `workflow_dispatch` candidate builds, attestations, and Pages deployments after detached approval.
4. **`transparency_witness`** — external, separate-org operator co-signing/recording `c2sp-tlog-checkpoint-v1` heads to detect split views or rollbacks.
5. **`org_owner`** — administers GitHub org ownership, billing continuity, registrar/domain custody, and emergency account recovery.

---

## 2. Seven succession scenarios

| # | Scenario | Required action | Verification invariant preserved |
|---|---|---|---|
| **1** | **`permanent_founder_absence`** | Remaining stewards (or community fork under Apache-2.0 if only 1 owner existed) assume canonical stewardship, rotate `CODEOWNERS` and `security/reviewers.json` via reviewed PRs, and issue a signed succession notice binding `canonical_project_id: "race-to-zero/v1"`. | Existing `events/ledger.jsonl`, checkpoints, and Lean checkers replay identically; Stage gates never auto-open. |
| **2** | **`compromised_founder_credentials`** | Immediately revoke compromised GitHub account access, suspend affected subsystems via `SuspensionController`, invalidate post-compromise checkpoints/tokens, and audit every commit since the last clean witnessed tree head. | Unsigned or compromised commits cannot bypass external witness comparisons or deterministic proof replay. |
| **3** | **`signing_key_loss_or_compromise`** | Append revocation record for the compromised/lost key ID to `transparency/keys/keyring.json` (retaining old public key read-only for pre-revocation items). Generate a fresh offline `hybrid-ed25519-ml-dsa-65` keypair, publish via reviewed quorum PR, and re-verify downstream items via `transparency/recovery.py`. | Lost keys never authorize ignoring old revocations or trusting unsigned replacement checkpoints. |
| **4** | **`revoked_or_unavailable_maintainer`** | Mark steward `revoked` (with `revoked_utc`) in `security/reviewers.json` via reviewed PR by remaining distinct-org maintainers; if active count drops below quorum (`< 2` distinct orgs), release/promotion gates **automatically fail closed (`BLOCK`)** until replaced. | Dropped quorum pauses approvals rather than permitting solo self-approval. |
| **5** | **`governance_dispute`** | Conduct dispute resolution publicly in one thread tied to immutable commits and `RTZ-NNNNNN` IDs. Neither side may erase `events/ledger.jsonl`. If unresolved, any faction may fork cleanly under Apache-2.0; external witnesses preserve the pre-split Merkle root. | Forked histories remain transparently comparable by deterministic `rtz reconstruct` and Lean replay. |
| **6** | **`expired_reviewer_registry`** | When `expires_utc` passes on `security/reviewers.json`, all approval gates fail closed automatically (verified **operational** in `security/continuity_rehearsal.py`). Renew only through a reviewed multi-org PR updating `updated_utc`, `expires_utc`, and `governance_commit_sha`. | Expired authority never silently renews itself. |
| **7** | **`canonical_github_org_loss`** | Restore both repositories from verified independent mirrors (see [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md)), verify `events/ledger.jsonl` and checkpoint consistency against witnessed roots, update `PUBLIC_SITE_ORIGIN` / `rtz-continuity-manifest-v1` with a freshly signed succession notice, and point community docs to the verified successor origin. | Never auto-trust a replacement URL simply because GitHub is unavailable (`PinnedProjectTrust`). |

---

## 3. Non-negotiable rule

Even during an emergency succession, **zero shortcuts are allowed**:
- Do not disable Lean 4 replay, `check_axioms.py`, `verify-dist.mjs`, or `release_gates.py`.
- Do not allow AI/bot logins (`ai_or_bot_allowed: false`) or same-owner duplicate accounts to fill human quorum seats.
- **Role separation enforced by default (`L-13` resolved):** `security/succession.py` defaults **`require_role_separation: bool = True`** across all 7 `evaluate_succession_scenario()` paths, rejecting conflicting dual roles without opt-in.
- **Current-governance revocation at release time:** release verification checks **`current_governance_registry`** live (never relying only on historical snapshots), blocking revoked reviewers immediately (`25_revoked_in_current_governance`).
- Stage 0 remains **`HOLD`** and Stages 1–4 remain **`BLOCK`** until real independent human stewards exist and sign off.
