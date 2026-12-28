# Recovery Runbooks & Founder Hardening Checklist

> **Never hide a failure. Freeze the affected path, link the reversal, re-verify descendants, and publish the exact audit trail.**

This document gives actionable recovery steps for 9 failure scenarios—complementing [`docs/INCIDENT_RUNBOOK.md`](INCIDENT_RUNBOOK.md), [`docs/PROJECT_CONTINUITY.md`](PROJECT_CONTINUITY.md) (`operational: 3`, `simulated: 6`, `unprovisioned: 1`), [`docs/SUCCESSION.md`](SUCCESSION.md), [`docs/OFFLINE_RECONSTRUCTION.md`](OFFLINE_RECONSTRUCTION.md), and [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md)—and lists founder-only GitHub organisation settings cleanly separated from repository code controls.

Where cascading invalidation applies, run re-verification via `transparency/recovery.py` (when wired in your checkout) and rebuild public views strictly from `events/ledger.jsonl` (`rtz reconstruct` and `python3 -m tools.export_snapshot`).

---

## 1. Nine recovery runbooks

### 1. Compromised maintainer account
- **Immediate:** Pause intake (`intake_paused: true`), revoke the account's GitHub org/repo write permissions and team membership, cancel any queued manual Actions runs, and rotate any affected tokens.
- **Audit:** Review every commit, branch-protection edit, `CODEOWNERS` edit, workflow change, and `events/ledger.jsonl` entry authored since the suspected compromise window. Check `latest.checkpoint` against external witnesses / git mirrors.
- **Recover:** Revert unauthorised changes via reviewed PR on a clean branch; re-run full CI + `rtz log verify`; if a release key was exposed, execute Scenario 2. Record the recovery decision publicly while keeping private incident evidence redacted.

### 2. Revoked or compromised signing keys
- **Immediate:** Stop issuing new checkpoints or attestations with the compromised key ID. Append a public revocation record to `transparency/keys/keyring.json` (keeping the old public key archived strictly for historical verification of pre-revocation items).
- **Audit:** Identify every checkpoint, discovery receipt, or benchmark report signed after the last known-good timestamp (or suspect window).
- **Recover:** Generate a fresh offline **`hybrid-ed25519-ml-dsa-65`** keypair outside git and CI; publish the new public key via reviewed release + Sigstore attestation; re-sign clean verified checkpoints; flag untrusted post-compromise receipts and re-verify affected entries via `transparency/recovery.py`.

### 3. Incorrect mathematical specification
- **Immediate:** Pause intake for the affected `race_id` (`spec_version`). Freeze disputed record awards and points tied to that version.
- **Audit:** Confirm the missing requirement (e.g., omitted gradient, wrong mask, flawed tolerance, uncharged helper work, or incorrect zero threshold). Credit the reporter with **50 pilot points** if confirmed.
- **Recover:** Publish a **linked correction / suspension** in `events/ledger.jsonl` (never delete history); mark affected records `suspended` or `withdrawn` as warranted; publish a corrected **`spec_version + 1`** under `challenges/<ID>/v<N>/` with new regression tests; cascade re-verification to dependent entries (`transparency/recovery.py`); rebuild snapshots and leaderboard.

### 4. Unsound verification result (checker or axiom defect)
- **Immediate:** Halt scoring and intake for every race depending on the defective Lean checker, semantic rule, or pipeline stage.
- **Audit:** Produce a minimal counterexample (add it permanently to `challenges/corpus/sbean/` or negative test fixtures). Check `check_axioms.py` and Lean kernel version.
- **Recover:** Patch the checker under two-reviewer sign-off; run **cascading re-verification** via `transparency/recovery.py` over *every* accepted entry and descendant created with the defective checker digest; append linked `withdrawn` / `reinstated` events; rebuild leaderboard, points, and `rtz-snapshot-v1`.

### 5. Defective compiler release (e.g., upstream Bean / LLVM / CUDA bug)
- **Immediate:** Fail closed on the affected toolchain digest; pause compilation/lowering dispatch for impacted targets. (Example: confirmed upstream `bean-lang==0.5.3` `bean_cbean.verify_cbean_strict:75` `AttributeError` fails closed automatically.)
- **Audit:** Identify every lowered artifact and benchmark report built with the defective compiler hash.
- **Recover:** Pin back to the last verified compiler revision in `checkers/bean/upstream_pins.json` / `pyproject.toml`; prepare an isolated upstream fix branch with repro + regression tests following `ADR-014` (founder approval before push/PR); revalidate affected challenges and re-verify downstream entries (`transparency/recovery.py`) before adopting any upgrade.

### 6. Invalid benchmark measurement
- **Immediate:** Quarantine the affected timing report ID (`quarantined` status) and remove it from active speedup plots while preserving the immutable raw entry and failure reason.
- **Audit:** Check whether the defect affects *only* timing (e.g., missing L2 rotation, warm-up leak, thermal throttling, omitted prep/backward work) or also invalidates the underlying mathematical proof.
- **Recover:** Confine timing-only defects to timing evidence (valid Lean-proved work records stand untouched). If the underlying proof is affected, escalate to Scenario 3 or 4. Append a linked correction event and re-run paired confirmation on an approved clean host.

### 7. Compromised benchmark operator
- **Immediate:** Revoke the operator's asymmetric key ID in the operator registry, reject all active/pending manifests assigned to that operator, and quarantine every host controlled by that operator's organisation.
- **Audit:** Flag all `T1` (single-operator) and `T2` (paired with that org) timing claims involving the revoked operator; verify no private credentials, GitHub tokens, or write access existed on the worker (isolated design guarantees zero GitHub write path).
- **Recover:** Re-run fresh confirmation benchmarks on clean, distinct-organisation hosts; re-evaluate affected `T2` claims via `transparency/recovery.py`; preserve full revocation history publicly.

### 8. Unavailable upstream dependency (PyPI, npm, elan, GitHub registry, etc.)
- **Immediate:** Keep affected optional paths cleanly returning `unavailable` (never downgrade to weaker verification or skip strict checks).
- **Audit:** Confirm whether existing pinned local caches / pure-stdlib core (`dependencies = []`, Lean `4.14.0`, offline `rtz verify`) remain unaffected.
- **Recover:** Continue core verification, Lean replay, and offline audit from cached/vendored-mirror archives verified by SHA-256; do not silently swap to unreviewed alternative packages or unpinned versions. When switching sources, review licences and pin exact hashes under `ADR-014`.

### 9. GitHub outage (API, Issues, Actions, or Pages unavailable)
- **Immediate:** Stop polling loops (clients back off exponentially and honor `Retry-After`). Do not lose local drafts or reviewed queues.
- **Audit:** Confirm the last verified `rtz-snapshot-v1`, `events/ledger.jsonl`, `latest.checkpoint`, and external mirrors remain intact.
- **Recover:** Read-only discovery, local `.sbean`/JSON validation, Lean `4.14.0` replay, `rtz verify`, and `rtz reconstruct` continue fully **offline**. If prolonged outage affects public access, rebuild and serve the identical static site on an alternate host by setting `PUBLIC_SITE_ORIGIN` (`docs/GOVERNANCE.md`). Sync deferred Issues/batches once GitHub recovers.

---

## 2. Containment runbooks & independent subsystem suspension

### (a) Compromised worker (`BOT_VERIFIER_RUNNER` / disposable CPU node)
- **Immediate:** Suspend `verification` independently via `SuspensionController` (see `(d)` below), revoke the worker's asymmetric key ID, kill any active `bwrap`/`systemd-run` cgroup unit, and quarantine the host.
- **Audit:** Identify every receipt signed by the worker key since last clean attestation; verify worker had zero GitHub write tokens, zero `/home`/secret mounts, and zero network access (`security/sandbox.py`).
- **Recover:** Rebuild host from clean image, rotate/issue a new worker key outside git, re-run independent verification across affected receipts, and resume `verification` only with multi-maintainer quorum.

### (b) Revoked operator (`BENCHMARK` host / org)
- **Immediate:** Suspend `benchmarking` (or revoke the operator key ID in the operator registry), reject all pending/active signed manifests assigned to that operator, and quarantine all hosts under that operator's organisation.
- **Audit:** Flag all `T1` and `T2` timing entries involving the revoked operator; verify revocation history remains append-only (never deleted).
- **Recover:** Re-assign fresh confirmation seeds to clean distinct-organisation operators after freeze; keep valid Lean-proved work records untouched unless proof integrity is implicated.

### (c) Disputed record & cascading descendant recheck
- **Immediate:** Freeze the disputed `RTZ-NNNNNN` entry and any linked point awards without erasing the record. Open or attach one public dispute thread scoped to `race_id` + `spec_version`.
- **Audit:** Reproduce the counterexample, axiom check, resource bound, or semantic rule failure; credit confirmed bug reporters with **50 pilot points**.
- **Recover:** Run cascading descendant re-verification via `transparency/recovery.py` across every child entry referencing the disputed `parent_content_sha256`; append linked `withdrawn`, `superseded`, or `reinstated` events; rebuild leaderboard, points, and `rtz-snapshot-v1` via `rtz reconstruct` and `python3 -m tools.export_snapshot`.

### (d) Independent subsystem suspension & resume (`pipeline/flags.py` · `SuspensionController`)
Four subsystems can be suspended and resumed **independently** without taking the whole site offline: **`intake`**, **`verification`**, **`benchmarking`**, and **`publication`**.

- **Unilateral pause:** any authorised **`T4_REVIEWER`** or **`T5_MAINTAINER`** can immediately suspend one or more subsystems with an auditable reason.
- **Quorum / distinct-maintainer resume:** resuming a suspended subsystem requires **distinct maintainer approval meeting `min_resume_maintainers` (default `2`)**—no solo self-resume.
- **Strict rejection:** all **`BotRole`** identities (`BOT_INTAKE_SCREENER`, `BOT_VERIFIER_RUNNER`, `BOT_DATA_PUBLISHER`) and lower tiers (**`T0`–`T3`**) are unconditionally rejected for both suspend and resume actions (`AutonomyFlagError`).

---

## 3. Founder-only organisation & security hardening checklist

*(These items require **founder / GitHub org admin action** and **cannot** be completed by repository code alone.)*

### Already implemented in code (for contrast)
- [x] Pure-stdlib core Python, 28-node `.sbean` positive AST allowlist, positive `capsule_json` key allowlists, 10-dimension `checkers/pipeline.py`, `.obean` v1 restrictions, `comms/` 14 safeguards, `transparency/` hybrid `Ed25519` + `ML-DSA-65`, `verify-dist.mjs`, and 40-char SHA-pinned read-only CI / manual `workflow_dispatch` `deploy.yml` & `release-attestation.yml`.
- [x] Private Vulnerability Reporting enabled and `main` branch protection configured (initial `CODEOWNERS`: `@Chokyotager`).

### Still required by the founder / org admin (before competitive launch)
- [ ] **Hardware MFA keys (FIDO2/WebAuthn):** enroll physical security keys on founder/maintainer GitHub accounts and registrar accounts; store offline recovery codes safely.
- [ ] **Second independent human maintainer / reviewer:** appoint at least one distinct person (not a second account of the founder) in `.github/CODEOWNERS` and org governance.
- [ ] **2-of-3 release approval & `enforce_admins`:** once 3 trusted maintainers exist, require 2 independent approvals for trusted paths, protected `github-pages` environment deployments, and `release-attestation.yml`, and tighten `enforce_admins: true` on `main`.
- [ ] **Offline signing keys:** generate production `hybrid-ed25519-ml-dsa-65` keys on an air-gapped/offline device (backed by hardware protection where available) and publish only public keys in `transparency/keys/keyring.json`.
- [ ] **Independent external transparency witness & git mirror:** arrange at least one separate party/organisation to mirror both repos and independently record signed `c2sp-tlog-checkpoint-v1` heads.
- [ ] **Dedicated isolated GPU hosts (cgroups v2):** provision approved, non-personal, network-free GPU hosts with Linux cgroups v2 / container / microVM isolation (never public self-hosted Actions runners) and written daily budget consent before activating `BENCHMARK` mode.
- [ ] **Dedicated private conduct contact & legal review:** add a non-public conduct email in `CODE_OF_CONDUCT.md` and complete legal review before touching any code/data from `gpu-mode/reference-kernels` (June 9 Researcher Reciprocity License).
- [ ] **Optional custom domain hardening:** if purchasing a domain, enable registrar MFA, auto-renew, TXT verification, avoid wildcard DNS, enforce HTTPS, and update `PUBLIC_SITE_ORIGIN`.
