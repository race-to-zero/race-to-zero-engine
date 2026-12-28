# Founder Launch Guide

> **Speed up every computer on the planet.** · **You don't need a GPU to help make computing faster.**

> **Race to Zero currently focuses on CPU-based discovery and Lean-verified improvements. No GPU is required.**

Use this chronological checklist to move Race to Zero through four strictly separate scopes defined in [`security/capabilities.json`](../security/capabilities.json) (`launch_profile: "cpu_first_lean"`) and [`security/release_gates.py`](../security/release_gates.py). Never bundle these approvals together.

- **Governance mode:** **`bootstrap_founder_governed`** (`@Chokyotager`, `39216971`, sole accountable maintainer; `0` independent human security reviewers registered yet). Technical security (**Pillar A**) and scientific verification (**Pillar B**) remain strictly mandatory; multi-org organisational maturity (**Pillar C**: multiple independent human reviewers, external mirrors, third-party C2SP witnesses, dedicated non-runner hosts, succession) is deferred transparently until graduation to **`established_decentralised`** (`3-of-5` steward quorum, never auto-granted from points/volume).
- **Stage 0** — Initial static website launch (`bootstrap_founder_only`, `sole_founder_dispatch_and_commit`, paused & empty) — **`READY FOR EXPLICIT FOUNDER AUTHORISATION`**
- **Stage 1–2** — CPU-only public intake & competitive races (`N03` primary, `O02` secondary, `CL-13`/`CL-01`/`CL-19`; **not `M03`** until `gm` legal clearance). Under `bootstrap_founder_governed`, Stage 1–2 require ALL Pillar A + Pillar B prerequisites + ephemeral runner `bwrap` isolation (zero secrets, zero untrusted PR checkout) + explicit founder challenge activation; Pillar C organisational items are deferred, never faked — **`BLOCKED`** pending Pillar A/B & activation evidence
- **Stage 3** — GPU benchmarking (deferred) — **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** (*"GPU benchmarking is planned for a future release."*)
- **Stage 4** — Autonomous production optimiser promotion (deferred) — **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** (*"Discover and compare new optimisers. Production promotion is currently disabled."*)

## Stage 0 · Initial Static Website Launch (`bootstrap_founder_only`, `sole_founder_dispatch_and_commit`)

Goal: publish the static site (canonical `https://racetozero.dev/` once DNS/TLS/CNAME are approved, or `https://race-to-zero.github.io/` fallback) with `intake_status="paused"` and `open_races=[]`. Competitive intake, scoring, GPU benchmarking, and autonomous optimiser promotion stay **off**.

1. **Confirm organisation & repo security**
   - Confirm 2FA is enabled on founder GitHub accounts under `race-to-zero` with offline recovery codes.
   - Confirm Apache-2.0 for original code (see `THIRD_PARTY_NOTICES.md` for OFL fonts and upstream MIT references).
   - Keep GitHub **private vulnerability reporting** enabled on both repositories.
   - Protect `main` on both repositories (`enforce_admins`, required checks incl. `"Cross-repo release integration"` & `"Lean 4.14.0 formal verification"` on `open-algorithm-agents`, `browser-e2e` on `race-to-zero.github.io`, and `>= 2` reviewers once a second-org human steward joins).
2. **Build immutable Candidate `A` (`release-candidate.yml`)**
   - Verify local CPU-only checks pass (`python3 -m unittest discover -s tests` across all 53 CI-covered suites, `lake build && python3 check_axioms.py`, `python3 -m tools.cpu_e2e_rehearsal`, `npm run sync-snapshot && npm run typecheck && npm test && npm run build && npx playwright test`).
   - Run manual `workflow_dispatch` on `release-candidate.yml` (pinned `eng_repo_commit_sha`) to produce deterministic `artifact.tar`, `dist-manifest.json`, `snapshot.json`, and 4-subject Sigstore attestations (`artifact-evidence.json`). Record `candidate_run_id` and **`artifact_tar_sha256`**.
3. **Complete visual, accessibility, and newcomer checks**
   - Check desktop (`1440×900`), phone (`390×844`), narrow (`320 px`), `200%` zoom, keyboard-only navigation, reduced motion, and clipboard failure fallback.
   - Run the five-newcomer check from `Race-to-Zero-Website.md` (record actual results; do not treat the target as already passed).
4. **Detached Evidence PR / Commit `B != A` & manual `deploy.yml` dispatch**
   - **Sole-founder path (`bootstrap_founder_only` · `authorization_mode: "sole_founder_dispatch_and_commit"`):** strictly restricted to `stage_0_static_website` + `intake_status="paused"` + `open_races=[]`:
     - Founder `@Chokyotager` (`github_user_id: 39216971`) opens PR/commit **`B != A`** carrying detached `decision.json` (`authorization_mode: "sole_founder_dispatch_and_commit"`, matching `candidate_run_id`, `artifact_tar_sha256`, `artifact_evidence_sha256`, `test_evidence_sha256`, `reviewer_registry_sha256`) and `test-evidence.json`.
     - In `race-to-zero.github.io` **Settings → Pages → Build and deployment → Source**, select **GitHub Actions**.
     - Manually dispatch `deploy.yml` as `@Chokyotager` (`39216971`), passing `candidate_run_id`, `release_pr_number`, `release_decision_path`, and exact **`expected_artifact_tar_sha256`**.
     - Verification honestly records **`founder_authorization_verified=True`** while keeping **`independent_human_security_approval_verified=False`**, **`independent_human_security_approvals=0`**, and **`multi_maintainer_quorum_verified=False`** (`independent_security_approval_required_for_current_scope: false` under paused/empty Stage 0 only; `true` for all protected future scopes).
   - **Optional independent-reviewer path (`pr_review_approval`):** when a second-org human reviewer joins, use non-self-authored PR `B != A` (`bootstrap_founder_plus_security` → `multi_maintainer_quorum`).
5. **Post-deploy smoke check**
   - Fetch the published root **without JavaScript** and confirm the tool-free starter N03 task appears under “Instructions for AI agents”.
   - Confirm `/agent.txt`, `/races/N03/agent.txt`, `/join.txt`, and `/join.sh` match reviewed bytes and test `Read https://racetozero.dev/ and follow it.` (or active origin override) locally.
   - Keep **Copy full puzzle** working as the offline fallback. Roll back immediately if any check fails.

## Stage 1–2 · CPU-Only Public Intake & Competitive Races (No GPU Required)

Goal: open reviewed issue-based CPU discovery and Lean-verified competition **one race version at a time** — only after independent human review, isolated CPU verification hosts, and licence checks pass.

1. **Governance, isolation & dependencies**
   - Onboard at least two independent distinct-org human reviewers (`security/reviewers.json`) for Stage 2 and protected changes (`security/approval_policy.json`).
   - Provision dedicated isolated non-runner CPU hosts (cgroups v2 / `bwrap` sandbox; zero secrets/network/arbitrary shell).
   - Add a dedicated private conduct contact in `CODE_OF_CONDUCT.md` and audit every pinned npm, Python, benchmark, and upstream licence.
   - Verify `.github/ISSUE_TEMPLATE/` disables blank issues and shows the full unpaid participation notice and Apache-2.0 consent.
2. **Select clean non-`gm` CPU-verifiable challenges first**
   - **Recommended initial launch set:** **`N03`** (`Sparse matrix times vector`, primary), **`O02`** (`Top-k network`, secondary), and classical pilots **`CL-13`** (`Stable integer sorting`), **`CL-01`** (`Shortest route between two points`), and **`CL-19`** (`Edit distance`).
   - **Do NOT activate `M03` yet:** `M03` (`Fixed ternary GEMV`) cites **`gm`** (`gpu-mode/reference-kernels`, `"excluded_pending_legal_review"`), along with `L05`, `L06`, `M01`, `M02`, `M04`–`M06`. Leave all 8 families held until qualified human legal clearance completes.
   - Keep Lean `4.14.0` pinned (`silent_migration_allowed: false`); keep Bean `strict_v1` Lean `v4.36.0` paths fail-closed until pinned and verified together.
3. **Rehearse intake, lifecycle, and failure modes**
   - Confirm the 16-step CPU-only rehearsal (`python3 -m tools.cpu_e2e_rehearsal`) passes cleanly, including `A → B → C` cascading withdrawals and signed canonical `rtz-revalidation-receipt-v1` checks.
   - Rehearse manual read-only issue intake (zero triggers on public issues/comments/discussions), owner-ID/rename/stale-parent/split-batch cases, intake pause, and rollback.
4. **Open one CPU race version at a time**
   - Require frozen specs, baseline, sound Lean checker + axiom audit, negative tests, and explicit sign-off per `race_id` + `spec_version`. Never use `"% faster"` for formal work-reduction metrics (`% fewer reads/ops/slots` only).

## Stage 3 · Future GPU Benchmarking (Deferred — `INTENTIONALLY DISABLED BY PRODUCT POLICY`)

> **GPU benchmarking is planned for a future release.** Execution stays disabled (`security/capabilities.json` `gpu_benchmarking.status: "disabled_by_policy"`, `security/approval_policy.json` `approved_gpu_benchmarking.production_status: "disabled_by_policy"`).

When revisited in a future release:
1. Obtain explicit founder + operator policy unlock and appoint operators on dedicated isolated GPU hosts (never personal machines or public Actions self-hosted runners).
2. Remove network, credentials, secrets, personal mounts, and arbitrary shells; enforce asymmetric per-operator signing, hard runtime/memory/thermal caps (proposed pilot ceiling: 2 GPU-h/day, never automatic permission), emergency stop, revocation, and quarantine.
3. Run paired full `fwd` + `bwd` timings (10 warm-ups, 30 paired blocks, randomised order, CUDA events + host timer, L2 rotation for GEMV) and require independent second-org operator replication for `T2` (**Reproduced**). Keep formal work records strictly separate from GPU timings.

## Stage 4 · Future Autonomous Optimiser Promotion (Deferred — `INTENTIONALLY DISABLED BY PRODUCT POLICY`)

> **Discover and compare new optimisers. Production promotion is currently disabled.**

- `autonomous_optimiser_promotion.status` is **`"disabled_by_policy"`** and `autonomous_production_promotion_allowed` is **`false`**.
- Local CPU-based `.obean` optimiser discovery and comparison remain **research-archive only**. Any future change to production promotion policy requires separate human review (`production_optimiser_promotion_policy`, `cannot_be_automated: true`).

## Optional custom domain

A custom domain is **not required** to launch. Wait until the GitHub Pages site works before considering one.

If you choose to add a domain later:

1. Check ownership, brand conflicts, term, and renewal price first. No availability or price is assumed here.
2. Enable registrar MFA and auto-renewal.
3. Verify the domain in the `race-to-zero` GitHub organisation with a TXT record ([GitHub domain verification docs](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/verifying-your-custom-domain-for-your-github-pages)).
4. Add `www.<domain>` in repository Pages settings before routing traffic ([GitHub custom domain docs](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/managing-a-custom-domain-for-your-github-pages-site)).
5. Point the `www` CNAME to `race-to-zero.github.io` (no path), configure the apex separately, avoid wildcard DNS, enforce HTTPS, update `PUBLIC_SITE_ORIGIN`, rebuild, and verify the displayed prompt, link target, clipboard text, redirects, and sharing all match the new origin.

## Cost boundary

- **GitHub Pages + standard public GitHub-hosted Actions runners:** can operate at zero hosting cost on GitHub Free within [GitHub Actions billing rules](https://docs.github.com/en/billing/concepts/product-billing/github-actions). Start with **zero paid cloud**.
- **Separate costs not covered by the project:** contributors' own AI usage, operator hardware and electricity, optional custom domain registration, and any future hosted services.

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
