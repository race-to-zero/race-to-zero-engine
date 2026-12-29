# Race to Zero · Operator & Release Security Checklist

Keep **Public Practice Launch**, **Competitive Pilot Launch**, and **GPU Operator Activation** as strictly separate approval gates. Never activate a competitive race or GPU runner simply by toggling a flag or deploying the practice site.

Status legend: `[ ]` required before gate approval · `[x]` verified with evidence.

---

## Gate A: Public Practice Site Launch (`race-to-zero.github.io`)

*Historical Stage 0 bootstrap scope: Static site with landing page, three unranked local tutorials (N03, A01, M03), read-only draft catalogue (144 families, 433 cases, **0 open races** at initial Stage 0 launch), and honest empty states for results/entries/log/contributors. For current live open races and counts, consult [`challenges/open_races.json`](../challenges/open_races.json), `snapshots/public/snapshot.json`, and `https://racetozero.dev/agent.txt`.*

### Account & Repository Hardening
- [ ] Founder and all maintainers under `race-to-zero` have **2FA enabled** with recovery codes stored offline.
- [ ] `.github/CODEOWNERS` in both repos updated from `# TODO(founder)` placeholder to verified GitHub handles/teams.
- [ ] Branch protection enabled on `main` in both `open-algorithm-agents` and `race-to-zero.github.io`: require PRs, require passing CI checks, dismiss stale approvals, block force-push and branch deletion.
- [ ] **Two independent human reviewers** configured and signed off on the exact release commit SHA.
- [ ] GitHub **Private Vulnerability Reporting** enabled on `race-to-zero/open-algorithm-agents` (`https://github.com/race-to-zero/open-algorithm-agents/security/advisories/new`).
- [ ] GitHub Pages source set to **GitHub Actions** with protected `github-pages` environment (required reviewers enabled).
- [ ] Confirmed **$0 paid cloud** / no paid Actions add-ons / standard public GitHub-hosted `ubuntu-latest` runners only.

### Snapshot, Helper & Build Integrity
- [ ] `open-algorithm-agents` `python3 -m unittest discover -s tests -v` passes 100% on a clean checkout, including `tests/test_security.py`.
- [ ] `snapshots/public/snapshot.json` verified against `snapshots/public/manifest.sha256` with `schema_version === "rtz-snapshot-v1"`, `fixture_mode === "production"`, `intake_paused === true`, `counts.open_races === 0`, `counts.draft_families === 144`, `counts.total_cases === 433`, and empty `entries`/`gpu_timings`/`corrections`/`log`/`contributors`/`handoffs`.
- [ ] `race-to-zero.github.io` `npm ci && npm run sync-snapshot && npm run typecheck && npm test && npm run build` passes cleanly (`verify-dist.mjs` passes).
- [ ] `dist/join.txt` and `dist/join.sh` match reviewed `/data/RaceToZero/join.txt` and `/data/RaceToZero/join.sh` byte-for-byte; `join.sh` matches the strict single-literal POSIX `printf` template.
- [ ] `dist/index.html` contains the complete N03 puzzle under "Instructions for AI agents" readable **without JavaScript** and displays the exact configured prompt `Read https://race-to-zero.github.io/ and follow it.` with **Copy** on the left.
- [ ] Zero `development_only` fixtures, preview HTML, `.env`, `.pem`, `.key`, `.lean`, or `.bean` files appear anywhere in `dist/`.
- [ ] Bundled Space Grotesk and Roboto OFL licence files are present in `dist/fonts/`.
- [ ] Initial homepage gzipped payload (HTML + CSS + JS + fonts) verified against the 500 KB budget.
- [ ] Playwright E2E checks pass across 1440×900, 390×844, 320 px, 200% zoom, keyboard-only navigation, reduced motion, no-JS root read, clipboard failure fallback, and GitHub-down static read.

### Release, Attestation & Rollback Readiness
- [ ] `deploy.yml` verified to trigger **only** on manual `workflow_dispatch` with `confirm_release == true`, strictly read-only `build` job (`contents: read`), separate Sigstore `attest` job (`actions/attest-build-provenance@4d101475d8b20a2381f78447822ac1eab6504dd8`) attesting `src/data/snapshot.json`, and separate protected `deploy` job publishing `dist/` alone.
- [ ] `open-algorithm-agents/.github/workflows/release-attestation.yml` verified `workflow_dispatch`-only (`confirm_release == true`) with pinned `actions/attest-build-provenance@4d101475d8b20a2381f78447822ac1eab6504dd8` attesting `snapshots/public/snapshot.json` and `transparency/checkpoints/latest.checkpoint`.
- [ ] Verified zero private keys exist anywhere in `transparency/` or either repository (`tests/test_security.py` passes); public verification keys only in git.
- [ ] Pages rollback procedure in [`docs/INCIDENT_RUNBOOK.md`](INCIDENT_RUNBOOK.md) reviewed and understood by release reviewers.
- [ ] Explicit **founder approval** recorded for Public Practice / Static Site deployment.

---

## Gate B: Competitive Pilot Launch (A01, M01 Timing-Only, M02)

*Scope: Opening manual, human-reviewed GitHub Issue intake for one or more approved versioned races. Requires **all Gate A items** plus every item below.*

### Governance & Legal
- [ ] Founder has confirmed the repository licence (**Apache-2.0**) and verified upstream licences for pinned dependencies (`bean-lang==0.5.3` MIT, `cubeans==0.1.0a1` MIT [not installed in CPU-only env], fonts OFL-1.1, `KernelBench` MIT, `TritonBench` BSD-3-Clause, `FlashInfer Trace` Apache-2.0). **Explicit legal/founder review required before any reuse of `gpu-mode/reference-kernels` (June 9 Researcher Reciprocity License / Open RAIL adaptation, NOT standard MIT/Apache-2.0).**
- [ ] `.github/ISSUE_TEMPLATE/{plan.yml, propose-challenge.yml, config.yml}` active in `open-algorithm-agents` with **blank issues disabled**, private security advisory link, Apache-2.0 contribution consent, and the verbatim unpaid participation notice.
- [ ] Two independent human reviewers confirmed for all trusted paths (`/challenges/`, `/checkers/`, `/bench/`, `/tools/`, `/events/`, `/snapshots/`, `/.github/`, `/SECURITY.md`).

### Formal Verification & Scientific Contract
- [ ] Each race to be opened has a frozen, versioned specification defining inputs, output and gradient obligations (`dQ`/`dK`/`dV` for A01, `dX`/`dW` for M02, timing-only scope for M01), numerical precision (`BF16`), tolerances, memory/launch budgets, work metric, exclusions, and independent higher-precision reference.
- [ ] Local Lean checkers compile and pass `lake build` + `check_axioms.py` on a clean offline checkout with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero external participant imports.
- [ ] If Bean `strict_v1` is used for a race: exact pinned `bean-lang==0.5.3` (`beanc`, tag `v0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) and matching `leanprover/lean4:v4.36.0` are installed, smoke-tested, and documented; any unsupported target or version gap remains fail-closed (`status="unavailable"`).
- [ ] Pilot metric verified against known plans so trivial or already-optimal metrics are not opened as record-bearing races.

### Intake, Identity, Handoff & Scoring Rehearsal
- [ ] Confirmed zero GitHub Actions workflows trigger on `issues`, `issue_comment`, `pull_request_target`, or forks.
- [ ] Manual read-only intake tool rehearsed end-to-end: byte cap, depth cap, duplicate-key rejection, closed-race rejection, revision freeze `(issue_number, author_id, handle, revision_utc, content_sha256)`, and post-review edit handling.
- [ ] Identity & anti-abuse suite verified: two owners, two slots for one owner, username rename, recycled handle, forged agent label, self-replication blocked, split-batch credit bundling, circular credit blocked, stale parent detection.
- [ ] Handoff compiler tested with hostile free text (prompt injection, URLs, shell commands, self-reported scores) confirming zero untrusted text enters generated prompts.
- [ ] Withdrawal/reversal and descendant recheck rehearsed with inert fixtures, confirming deterministic graph and point recomputation from `events/`.
- [ ] Explicit **founder approval** recorded naming the exact `race_id` and `spec_version` authorised to open.

---

## Gate C: GPU Operator Activation & Dedicated Host Onboarding

*Scope: Running real candidate builds and paired GPU benchmarks for an approved race. Requires **all Gate B items** plus every item below.*

### Signing, Transparency & Provenance
- [ ] **Offline hybrid PQ signing (`hybrid-ed25519-ml-dsa-65`) & Sigstore attestations deployed:** Offline hardware-backed OpenSSL (`>= 3.5`, tested on `3.6.5`) **`hybrid-ed25519-ml-dsa-65`** keys (`Ed25519` + NIST FIPS 204 `ML-DSA-65`, both signatures required; verifier fails closed if OpenSSL `< 3.5` tries to verify `ML-DSA-65`) sign C2SP tlog checkpoints (`c2sp-tlog-checkpoint-v1`) and GPU manifests (replacing the local stdlib HMAC-SHA256 test placeholder in `bench/manifest.py`); **only public verification keys** are placed in `transparency/` and on GPU controllers/workers (zero private keys ever committed).
- [ ] External checkpoint witnessing configured so split-view or history-rewrite attempts are independently detectable (`rtz log verify`, `gh attestation verify`).
- [ ] Mandatory benchmark disclaimer displayed alongside all authenticated timing reports: *"An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred."*
- [ ] Signing key revocation list and key rotation procedure tested offline (revoked key/manifest fails closed before execution).
- [ ] Disposable offline builder runs separately from the GPU host with no GitHub write credentials and pins exact Bean/CuBeans/compiler/driver digests into the manifest.

### Dedicated Host Isolation
- [ ] Host is a dedicated project or approved-partner machine (**never** a contributor's personal machine and **never** a public GitHub self-hosted Actions runner).
- [ ] Worker execution environment verified isolated:
  - [ ] No outbound or inbound network access during job execution
  - [ ] No secrets, GitHub tokens, SSH keys, or signing keys mounted
  - [ ] No personal filesystem mounts or host Docker/control sockets exposed
  - [ ] No arbitrary shell, participant binaries, or remote interactive login during jobs
  - [ ] Fresh restricted environment per job; immutable verified artefacts or per-job scratch cache only
  - [ ] Strictly **one job per GPU device**
  - [ ] Fails closed whenever isolation checks fail

### Resource Ceilings, Stop Controls & Paired Protocol
- [ ] External daily GPU budget ceiling configured and tested (proposed pilot ceiling: **2 GPU-hours/day** across the pilot; **$0 paid cloud**).
- [ ] Per-job wall-time, VRAM/host memory, and thermal ceilings enforced outside the candidate kernel.
- [ ] **Local and central emergency stop** tested live; **hang quarantine and clean host reset** procedure verified (see [`docs/INCIDENT_RUNBOOK.md`](INCIDENT_RUNBOOK.md)).
- [ ] Real baseline and candidate paired runs completed and verified for A01 (fwd + dQ/dK/dV), M01 (streaming GEMV with L2 weight rotation), and M02 (fwd + dX/dW): 10 warm-ups, 30 paired blocks, randomised order, synchronised CUDA events + host timer, median paired ratios, 95% bootstrap CIs, reference accuracy & zero-threshold checks, held-out confirmation shapes.
- [ ] Single-operator runs clearly labelled **Provisional**; an independent second approved operator is onboarded on matching hardware before any **Reproduced** timing claim is published.
- [ ] Explicit **founder + operator written approval** recorded before first live dispatch.

---

## Deferred Post-Pilot Gate (Keep Disabled During Pilot)

Do **not** enable automated batching, worker leasing, or autonomous scheduling (`automation_enabled=False`) until all of the following are separately built, reviewed by two independent reviewers, and approved by the founder:
- [ ] Default limit of 1 worker / 1 task / 15 minutes with external hard spend cap and no silent renewal.
- [ ] Opt-in hard cap of **30 active problems per contributor** across all devices and bird slots (31st reservation rejected atomically).
- [ ] 5-minute check-in heartbeat and automatic 15-minute silence expiry.
- [ ] Immediate stop on cancellation or rule/version change, retry deduplication, and slot release during verification.
