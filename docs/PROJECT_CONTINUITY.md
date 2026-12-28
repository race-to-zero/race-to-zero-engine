# Project Continuity Master Guide

> **Contributors provide discoveries. Independent operators establish performance. Everyone can inspect the evidence.**

This guide connects Race to Zero's continuity, succession, offline reconstruction, mirror/witness, and licence-provenance controls. It distinguishes what is **operational** today, what is **simulated**, and what remains **unprovisioned**.

**Current verified baseline:** `open-algorithm-agents` HEAD **`bb45172`** (CI run **`52348930517`**, all **4/4** jobs `success` including live sandboxed `Lean 4.14.0 formal verification`) and `race-to-zero.github.io` HEAD **`6ad0ee2`** (PR #1 merged, CI run **`52347121590`**, `success`). Canonical production origin is `https://racetozero.dev/` (`public/CNAME` remains absent pending DNS/TLS/Stage 0 approval).

---

## Companion documents

- [`docs/SUCCESSION.md`](SUCCESSION.md) — Target 3-steward quorum, separated roles, and 7 succession scenarios.
- [`docs/OFFLINE_RECONSTRUCTION.md`](OFFLINE_RECONSTRUCTION.md) — Clean offline build/replay runbook, pinned Lean `4.14.0`, and empirical Lean `v4.36.0` evaluation.
- [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md) — Multi-mirror / C2SP witness policy and domain-loss key pinning (`rtz-continuity-manifest-v1`).
- [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md) — Complete provenance audit across 21 registry refs, 144 families, and `gm` reciprocity legal flag.
- [`docs/COMMUNITY.md`](COMMUNITY.md) — Unified human–agent identity, scoring, disabled GitHub Discussions, and 3-layer comms security.
- [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md) · [`docs/GOVERNANCE.md`](GOVERNANCE.md) · [`docs/RECOVERY.md`](RECOVERY.md).

---

## Continuity Readiness Matrix (`security/continuity_rehearsal.py`)

Totals: **`operational: 3` · `simulated: 6` · `unprovisioned: 1`** *(10 scenarios total — zero fake "ready" claims).*

| Scenario | Readiness status | What exists / caveat |
|---|---|---|
| `reviewer_registry_expiration` | **`operational`** | Enforced in code via `expires_utc` on `security/reviewers.json` (`rtz-reviewer-registry-v1`); fails closed on expiry |
| `malicious_or_stale_checkpoint` | **`operational`** | Detected deterministically by `transparency/checkpoint.py` and `rtz log verify` / `rtz continuity verify` |
| `clean_offline_machine_reconstruction` | **`operational`** | Validated offline via `tools/offline_manifest.py --check --include-site`, Lean `4.14.0` replay (`62` theorems), and `rtz reconstruct` |
| `founder_permanently_unavailable` | **`simulated`** | Rehearsed offline against target 3-steward quorum; live repo still has `@Chokyotager` solo bootstrap (`0` second-org reviewers) |
| `github_unavailable` | **`simulated`** | Read-only offline workflow works locally; external live mirrors are not yet provisioned |
| `personal_bean_repo_unavailable` | **`simulated`** | Local `bean-lang==0.5.3` / pinned SHA-40 metadata exists; `pypi_wheel_sha256` remains `null` and Lean `v4.36.0` build fails on 4/6 modules |
| `pypi_and_npm_unavailable` | **`simulated`** | Offline manifest tracks pinned deps; full air-gapped mirror cache is not yet hosted externally |
| `primary_domain_unavailable_or_compromised` | **`simulated`** | `PUBLIC_SITE_ORIGIN` + `PinnedProjectTrust` key-pinning exist; `racetozero.dev` DNS/TLS cutover is still held |
| `signing_key_loss_or_compromise` | **`simulated`** | Revocation & succession logic tested; live offline `hybrid-ed25519-ml-dsa-65` production keys are **not** yet provisioned (`provisioned_key_count: 0`) |
| `mirror_unavailable_or_inconsistent` | **`unprovisioned`** | All 3 mirror/witness slots in `transparency/continuity_manifest.json` (`codeberg_git_mirror`, `archival_bundle_mirror`, `c2sp_external_witness`) are `planned_unprovisioned` (`url: null`, `auto_trust_on_primary_outage: false`) |

---

## Founder-only administrative checklist

These actions require human / GitHub organisation admin authority and cannot be performed by code or AI agents:

- [ ] **GitHub org & branch-protection settings:** enable `enforce_admins: true` (once quorum exists), `required_signatures: true`, `required_approving_review_count >= 2`, and add missing required checks (`Cross-repo release integration`, `Lean 4.14.0 formal verification`) on `open-algorithm-agents`.
- [ ] **Hardware FIDO2 MFA:** enroll physical security keys on all founder/maintainer GitHub and registrar accounts; store recovery codes offline.
- [ ] **2nd and 3rd independent stewards:** onboard distinct-org, distinct-operator humans into `security/reviewers.json` via reviewed PRs (`min_distinct_orgs: 2`).
- [ ] **Offline `hybrid-ed25519-ml-dsa-65` signing keys:** run an air-gapped key ceremony and publish only public keys in `transparency/keys/keyring.json`.
- [ ] **External mirrors & C2SP witnesses:** provision independent Git forge, archival bundle mirror, and C2SP transparency witness; update `transparency/continuity_manifest.json` via signed PR.
- [ ] **GitHub Discussions activation:** keep `community/discussions.config.json` `enabled: false` until authorised; enable Discussions manually with zero `discussion`/`discussion_comment` workflow triggers.
- [ ] **`racetozero.dev` registrar, DNS & TLS custody:** verify domain ownership, enable registrar MFA/auto-renew, point DNS, enforce HTTPS, add `public/CNAME` only after Stage 0 approval.
- [ ] **Qualified human legal review of `gm`:** obtain formal review for `gpu-mode/reference-kernels` (June 9 Researcher Reciprocity License) before touching any derived code or test data (`8` families cite `gm`).
- [ ] **Upstream Bean PR approval:** review and authorise (or decline) pushing local-only branches `fix/cbean-strict-hybrid-attr` (`e599c88`) and `fix/gbean-v2-preserve-int-dtype` (`ef63e77`) per `ADR-014`.

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
