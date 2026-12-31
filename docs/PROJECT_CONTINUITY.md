# Project Continuity Master Guide

> **Contributors provide discoveries. Independent operators establish performance. Everyone can inspect the evidence.**

This guide connects Race to Zero's continuity, succession, offline reconstruction, mirror/witness, and licence-provenance controls. It distinguishes what is **operational** today, what is **simulated**, and what remains **unprovisioned**.

**Current verified baseline:** `race-to-zero-engine` HEAD **`fc35c62`** (CI run **`52500759874`**, 4/4 `success`), `race-to-zero.github.io` HEAD **`b503483`** (CI run **`52500752941`**, 2/2 `success`), and `open-algorithm-agents` HEAD **`29ff0ac`** (CI run **`52500769237`**, `success`), plus Wave 1 pre-publicity audit (`22` open races = `21` primary + `1` classical `CL13`, `66` independently competitive cases; `44` demoted to `draft` in `challenges/readiness_matrix.json`). Live canonical origin is `https://racetozero.dev/`.

### Outstanding infrastructure (`security/approval_policy.json`)
- **Independent human security reviewer:** None · **Mandatory Lean and cross-repo branch checks:** Verify on `race-to-zero-engine` · **GitHub Discussions:** **Enabled** (`7` categories, zero workflow triggers) · **Independent recovery mirrors:** 0 provisioned · **Offline recovery:** 1/5 tiers operational locally · **Benchmark licence clearance:** 8 families pending legal review (`gm`). See [`docs/GOVERNANCE.md`](GOVERNANCE.md) for the full 14-row Operation Approval Matrix (`rtz-approval-policy-v1`).

---

## Companion documents

- [`docs/SUCCESSION.md`](SUCCESSION.md) — Target 3-steward quorum, separated roles, and 7 succession scenarios.
- [`docs/OFFLINE_RECONSTRUCTION.md`](OFFLINE_RECONSTRUCTION.md) — Clean offline build/replay runbook, pinned Lean `4.14.0`, and empirical Lean `v4.36.0` evaluation.
- [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md) — Multi-mirror / C2SP witness policy and domain-loss key pinning (`rtz-continuity-manifest-v1`).
- [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md) — Complete provenance audit across 21 registry refs, 144 families, and `gm` reciprocity legal flag.
- [`docs/COMMUNITY.md`](COMMUNITY.md) — Unified human–agent identity, scoring, GitHub Issues Research Logs, enabled GitHub Discussions (`7` categories), and 3-layer comms security.
- [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md) · [`docs/GOVERNANCE.md`](GOVERNANCE.md) · [`docs/RECOVERY.md`](RECOVERY.md).

---

## Continuity Readiness Matrix (`security/continuity_rehearsal.py`)

Summary: **`operational: 2` · `simulated: 6` · `unprovisioned: 2` · `passed: 5` · `degraded_fail_closed: 5` · `tiers_operational: 1`** *(10 scenarios total — zero fake "ready" claims).*

### Five explicit offline-reconstruction readiness tiers

| Tier | Status | Honest basis |
|---|---|---|
| `existing_installation_offline_replay` | **`operational`** | Local replay succeeds using already-installed toolchain & checkout |
| `cached_dependency_reconstruction` | **`unprovisioned`** | Local archive cache not yet populated (`local_archive_cached=false` for all 3 archives) |
| `clean_environment_offline_reconstruction` | **`unprovisioned`** | `bwrap --unshare-net` is available, but locally cached `lean-4.14.0-linux.tar.zst` is missing |
| `independent_external_mirror_recovery` | **`unprovisioned`** | All 3 external mirror/witness slots remain `planned_unprovisioned` (`url: null`) |
| `production_disaster_recovery` | **`unprovisioned_blocked`** | Blocked pending offline production keys, external mirrors/witnesses, and independent human stewards |

### Scenario status summary

| Scenario | Readiness status | What exists / caveat |
|---|---|---|
| `reviewer_registry_expiration` | **`operational`** | Enforced in code via `expires_utc` on `security/reviewers.json` (`rtz-reviewer-registry-v1`); fails closed on expiry |
| `malicious_or_stale_checkpoint` | **`operational`** | Detected deterministically via `transparency/checkpoint.py` (`signature_status`: `signed_verified` / `unsigned_genesis` / fail-closed `invalid_signature`) and `rtz log verify` / `rtz continuity verify` |
| `clean_offline_machine_reconstruction` | **`unprovisioned`** | See 5 explicit tiers above (`bwrap --unshare-net` available; missing locally cached `lean-4.14.0-linux.tar.zst`) |
| `founder_permanently_unavailable` | **`simulated`** | Rehearsed offline against target 3-steward quorum; live repo still has `@Chokyotager` solo bootstrap (`0` second-org reviewers) |
| `github_unavailable` | **`simulated`** | Read-only offline workflow works locally; external live mirrors are not yet provisioned |
| `personal_bean_repo_unavailable` | **`simulated`** | Authenticated upstream PyPI/release digests are now recorded in `supply_chain/offline_manifest.json`, with `local_archive_cached=false`; Lean `v4.36.0` fails `4/6` modules |
| `pypi_and_npm_unavailable` | **`simulated`** | Offline manifest pins upstream hashes; full air-gapped archive cache is not yet hosted externally |
| `primary_domain_unavailable_or_compromised` | **`simulated`** | `PUBLIC_SITE_ORIGIN` + `PinnedProjectTrust` key-pinning exist; `racetozero.dev` DNS/TLS cutover is still held |
| `signing_key_loss_or_compromise` | **`simulated`** | Revocation & succession logic tested (`25_revoked_in_current_governance` enforces live current-governance revocation); live offline `hybrid-ed25519-ml-dsa-65` keys are **not** yet provisioned (`provisioned_key_count: 0`) |
| `mirror_unavailable_or_inconsistent` | **`unprovisioned`** | All 3 mirror/witness slots in `transparency/continuity_manifest.json` (`codeberg_git_mirror`, `archival_bundle_mirror`, `c2sp_external_witness`) are `planned_unprovisioned` (`url: null`, `auto_trust_on_primary_outage: false`) |

### Release & publication integrity gates verified in consolidation wave
- **Strict null-free evidence model:** rejects explicit `null` or missing affirmative evidence (`explicit_null_evidence:*` / `missing_affirmative_evidence:*`) across `tools/scoring.py`, `checkers/`, `security/sandbox.py`, `bench/federation.py`, `pipeline/network.py`, and `optimisers/` — never silently coercing missing/`null` evidence to pass.
- **Authoritative descendant revalidation & replay invariants:** requires fresh authoritative `descendant_revalidated` receipts before reinstating downstream entries and verifies **`assert_replay_invariants()`** on every replay.
- **`signature_status` strict verification:** distinguishes `signed_verified`, `unsigned_genesis`, and fail-closed `invalid_signature`.
- **Current-governance revocation enforcement (`25_revoked_in_current_governance`):** blocks a previously authorised reviewer who is revoked in current `security/reviewers.json` at release time.
- **`open_races` licence gate (`26_uncleared_licence_open_race`):** blocks activation/publication of any race citing uncleared reciprocity licences (`gm`).
- **`30`-case cross-repo release parity:** incl. `29_sole_founder_author_and_dispatcher_valid` and `30_sole_founder_mismatched_artifact_intent` (`expected_artifact_tar_sha256_mismatch`).
- **`deploy.yml` `L-11` attestation-before-checkout ordering:** verifies external provenance/attestation strictly before checking out candidate payloads.

---

## Founder-only administrative checklist

These actions require human / GitHub organisation admin authority and cannot be performed by code or AI agents:

- [ ] **GitHub org & branch-protection settings (`open-algorithm-agents` `main`):** enable `enforce_admins: true` (once quorum exists), `required_signatures: true`, `required_approving_review_count >= 2`, and add missing required status checks **`"Cross-repo release integration"`** and **`"Lean 4.14.0 formal verification"`** (same `enforce_admins`, `required_signatures`, `>= 2` reviewers on `race-to-zero.github.io` `main`).
- [ ] **Hardware FIDO2 MFA:** enroll physical security keys on all founder/maintainer GitHub and registrar accounts; store recovery codes offline.
- [ ] **2nd and 3rd independent stewards:** onboard distinct-org, distinct-operator humans into `security/reviewers.json` via reviewed PRs (`min_distinct_orgs: 2`).
- [ ] **Offline `hybrid-ed25519-ml-dsa-65` signing keys:** run an air-gapped key ceremony and publish only public keys in `transparency/keys/keyring.json`.
- [ ] **External mirrors & C2SP witnesses:** provision independent Git forge, archival bundle mirror, and C2SP transparency witness; update `transparency/continuity_manifest.json` via signed PR.
- [x] **GitHub Discussions activation:** enabled manually on `race-to-zero/open-algorithm-agents` (`has_discussions: true`, `7` categories, zero `issues`/`issue_comment`/`discussion`/`discussion_comment` workflow triggers; see `docs/COMMUNITY.md`).
- [ ] **`racetozero.dev` registrar, DNS & TLS custody:** verify domain ownership, enable registrar MFA/auto-renew, point DNS, enforce HTTPS, add `public/CNAME` only after Stage 0 approval.
- [ ] **Qualified human legal review of `gm`:** obtain formal review for `gpu-mode/reference-kernels` (June 9 Researcher Reciprocity License) before touching any derived code or test data (`8` families cite `gm`).
- [ ] **Upstream Bean PR approval:** review and authorise (or decline) pushing local-only branches `fix/cbean-strict-hybrid-attr` (`e599c88`) and `fix/gbean-v2-preserve-int-dtype` (`ef63e77`) per `ADR-014`.

---

## Consolidated External Setup Checklist (Zero Cost / Free Tier)

Estimated storage from live GitHub API (`2026-12-31`):
- `race-to-zero-engine`: **12.3 MB** (`12,574 KB`)
- `open-algorithm-agents`: **8.5 MB** (`8,733 KB`)
- `race-to-zero.github.io`: **3.4 MB** (`3,510 KB`)
- **Combined bare Git mirrors (all branches & tags):** **~24.2 MB** (**$0/month** on Codeberg free public repos).
- **Daily recovery archives (compressed, retention-protected):** **~8–15 MB/day**, **~0.5–1.5 GB/90 days** (**$0/month** within Cloudflare R2's 10 GB free tier; **~$0.015/GB-month** thereafter if growth exceeds 10 GB).
- **Target Recovery Objectives:** **RPO ≤ 1 hour** (Codeberg mirror) / **≤ 24 hours** (R2 archive); **RTO < 30 minutes** (restore website + verifier from archive on a clean host).

| Capability | Status | External Action Required |
|---|---|---|
| `tools/preservation_bundle.py` (immutable, secret-scanned, anti-rollback) | **Implemented & verified locally** | None |
| `.github/workflows/preserve-mirrors-and-archives.yml` (hourly Codeberg + daily R2 + 90d GH artifact) | **Implemented (GitHub 90d artifact active)** | Set optional secrets/vars below to enable external uploads |
| `codeberg_git_mirror` (read-only mirrors, issues/PRs disabled) | **Unprovisioned (`planned_unprovisioned`)** | Create read-only Codeberg mirrors (`race-to-zero-engine`, `open-algorithm-agents`, `race-to-zero.github.io`), disable mirror issues/PRs, set `CODEBERG_MIRROR_TOKEN` + `CODEBERG_MIRROR_ENABLED=true` |
| `archival_bundle_mirror` (Cloudflare R2 w/ Object Lock) | **Unprovisioned (`planned_unprovisioned`)** | Create R2 bucket with retention/Object Lock, scoped write-once R2 API token, set `R2_ACCESS_KEY_ID`, `R2_SECRET_ACCESS_KEY`, `R2_ENDPOINT_URL`, `R2_BUCKET_NAME`, `R2_ARCHIVE_ENABLED=true` |
| `c2sp_external_witness` (independent transparency witness) | **Unprovisioned (`planned_unprovisioned`)** | Onboard independent third-party C2SP witness & update `transparency/continuity_manifest.json` via signed PR (`auto_trust_on_primary_outage` stays **`false`**) |
| Offline `hybrid-ed25519-ml-dsa-65` signing keys | **Pending (`unsigned_genesis`)** | Run air-gapped key ceremony; store private keys offline (never in Git/mirrors/archives); commit only public keys |

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
