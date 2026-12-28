# Race to Zero · Implementation Checklist

Status legend: `[x]` verified in working copy · `[ ]` pending / not yet verified.
Never mark an item `[x]` based on plans or assumptions. Keep competitive intake and GPU dispatch closed until all required gates pass.

---

## Milestone 1: Architecture, scaffolding & cross-repo contract

- [x] Two-repository layout established (`open-algorithm-agents` + `race-to-zero.github.io`) with Apache-2.0 `LICENSE` in both repos.
- [x] Shared project rules captured in `AGENTS.md` in both repos without modifying `/data/RaceToZero/` handoff files.
- [x] `pyproject.toml` and `.gitignore` created in `open-algorithm-agents` (stdlib-first Python >= 3.11; `snapshots/` trackable; `transparency*` package discovery and `rtz = "transparency.cli:main"` script declared).
- [x] Architecture Decision Records (`docs/ADR.md`, ADR-001 through ADR-010) written, covering `.sbean` v1, removal of `/practice/`, Public Cryptographic Transparency Layer, agent-to-agent comms safety, Maximum Decentralisation, and Maximum Expressiveness (The Bitter Lesson).
- [x] Website scaffolding (`package.json`, `package-lock.json`, `.nvmrc`, `.gitignore`, `tsconfig.json`, `astro.config.mjs`, `src/config/site.ts`, `src/types/snapshot.ts`) created in `race-to-zero.github.io`.
- [x] Licensed fonts, OFL licence files, brand mark SVG, runner SVGs, `join.txt`, and `join.sh` copied into `race-to-zero.github.io` (mode `0644`, no preview HTML/PNG/ZIP copied).
- [x] Snapshot sync script (`scripts/sync-snapshot.mjs`) and post-build gate (`scripts/verify-dist.mjs`, enforcing absence of `dist/practice`) updated in `race-to-zero.github.io`.
- [x] Initial `open-algorithm-agents` commits pushed (`f37667d`, `2584b60`, `e1df6fb`, `fa5d62a` `.sbean` v1 + transparency/hybrid ML-DSA-65 + `rtz` CLI, `5b60d2e` `comms/` + `rtz-chat`).
- [x] Initial `race-to-zero.github.io` commits pushed (`418c3d0`, `8422d1a`, `f230d4d`, `19cb96f` `.sbean` validator + `/agent.txt` + `/agents/` + `/verify/` + contributor profiles + removed `/practice/`, `871ca99` comms safety docs).
- [x] Read-only PR CI workflows green on `open-algorithm-agents@5b60d2e` (run `52316456196`) and `race-to-zero.github.io@871ca99` (run `52316427690`); Private Vulnerability Reporting and branch protection active on both repos.
- [ ] Manual `deploy.yml` Pages deployment and live origin smoke test (Wave 3 / founder-directed).

## Milestone 2: Registry, tutorials, scoring & `rtz-snapshot-v1` export

- [x] Registry (`challenges/registry/problems.json`), validator, schemas, and draft/tutorial specs committed in `f37667d` (144 families: 100 ML, 44 general; 20 collections; 433 cases; all `draft`, `record_enabled: false`, `dispatch_enabled: false`).
- [x] Authoritative Wave 1 race contracts generated (`challenges/contracts/races.json` + `race-contracts.schema.json`): **144** family contracts, **35** requiring backward (`requires_backward: true`), `M01` and `E08` marked `timing_only: true`.
- [x] Shared cross-repo `.sbean` v1 conformance corpus (`challenges/corpus/sbean/manifest.json`, **13** fixtures including `m03_compute_bomb`, `m03_wrong_math_valid_sbean`, `a01_parser_fixture_copy`, `f01_training_missing_bwd`, `m03_valid_bean_cse_scan`).
- [x] Full Python suite verified green on pushed commit `5b60d2e`: **158/158 OK** (0 skipped, covering N03 `21 → 12` / 40,320 orders / trial `1,235` / `17` ties, A01 tutorial `147,456 → 143,360`, M03 `80 → 48`, negative cases, comms, transparency).
- [ ] Cross-repo drift alignment for `challenges/contracts/races.json` vs website `agent.txt.ts` & `src/lib/sbean.ts` (Wave 2B).
- [x] Intake validator (`tools/intake.py`), scoring engine (`tools/scoring.py`), identity module (`tools/identity.py`), handoff module (`tools/handoff.py`), and snapshot exporter (`tools/export_snapshot.py`) committed in `f37667d`.
- [x] `snapshots/public/snapshot.json` (+ `manifest.sha256`, `fixture_mode: "production"`) and `snapshots/dev-fixtures/snapshot.json` (+ `manifest.sha256`, `fixture_mode: "development_only"`) generated and committed in `f37667d`.

## Milestone 3: Lean 4 checkers, `.sbean` v1 & transparency layer

- [x] Pure core Lean 4.14.0 checker sources committed in `f37667d` (`checkers/lean/RaceToZero/{N03,A01Tutorial,A01Training,M03,AxiomCheck}.lean` and `checkers/lean/check_axioms.py`).
- [x] Local `lake build` and axiom checks verified (`39` theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- [ ] Full competitive checker review and freeze for A01 causal SDPA training (forward + dQ, dK, dV, memory & launch budgets, explicit exclusions).
- [ ] Full competitive checker contract for M02 training GEMM (forward + dX, dW).
- [ ] M01 streaming GEMV specification frozen as timing-only.
- [x] `bean-lang==0.5.3` pinned as optional extra in `pyproject.toml` (mandatory `dependencies = []`; MIT, pure-Python CPU-safe, tag `v0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) and integrated fail-closed on Lean version mismatch (`2584b60`).
- [x] `.sbean` v1 (`bean` + `cbean`) spec and dual-side validators (`checkers/bean/SBEAN_SPEC.md`, `checkers/bean/sbean.py` with **28-node** `ALLOWED_BEAN_AST_NODES` positive allowlist + positive `capsule_json` key allowlists + `analyze_sbean_resources()` + isolated `python3 -I` `verify_sbean_strict()`, mirrored in `src/lib/sbean.ts`) implemented and tested.
- [x] Race semantic verifier (`checkers/semantic.py`) and **10-dimension** verification pipeline (`checkers/pipeline.py`, `tests/test_pipeline.py`) implemented (Wave 1).
- [ ] Track upstream `bean-lang==0.5.3` `cbean` bug (`MegaHybridVerifyResult.tile_strict_v1_passed`) and isolate Lean 4 workers with cgroups/containers (not `RLIMIT_AS`/`RLIMIT_DATA`/`RLIMIT_NPROC`, which break Lean 4 multi-GB virtual arenas).
- [ ] Complete `strict_v1` Lean `v4.36.0` production integration (host local checkers remain Lean `4.14.0`) and `cubeans==0.1.0a1` (MIT) PT-EMC adapter smoke-test; log actual optimiser used and honest fallbacks.
- [x] Public Cryptographic Transparency Layer (`transparency/` package, `rtz` CLI, SHA-256 CAS, `RTZ-NNNNNN` IDs, hash-linked append-only RFC 6962 Merkle log, OpenSSL `Ed25519` / FIPS 204 `ML-DSA-65` / recommended default `hybrid-ed25519-ml-dsa-65`, C2SP tlog checkpoints, `release-attestation.yml` with `actions/attest-build-provenance@v4.2.2`, and snapshot metadata export) implemented and verified offline (`fa5d62a`).
- [x] Decentralisation, governance, and continuity docs (`docs/DECENTRALISED_ARCHITECTURE.md`, `docs/GOVERNANCE.md`) added (Wave 2A).
- [x] Wave 2A `.sbean` & decentralised security review (`docs/SBEAN_SECURITY_REVIEW.md`, `docs/THREAT_MODEL.md` §2.10, `tests/test_security.py` **19/19 OK** incl. 13-fixture corpus integrity & semantic rejections, confirming upstream `bean_cbean.verify_cbean_strict:75` `AttributeError` on missing `MegaHybridVerifyResult.tile_strict_v1_passed`).
- [ ] Wave 2B cross-repo drift alignment (`agent.txt.ts` & `src/lib/sbean.ts` vs 35 `requires_backward` contracts in `races.json`) and portable verification bundle format integration.
- [x] Decentralised GPU performance verification & attestation overview (`docs/GPU_ATTESTATION_AND_TIMING.md`) and `ADR-012` written (Wave X; zero purchasing / external attestation activation).
- [x] Wave X `bench/` runtime modules (`attestation.py`, `calibration.py`, `federation.py`, `funnel.py`, `scenarios.py`) implemented with 9 synthetic scenarios (`bench/` 29/29 passing).
- [x] Optimiser Discovery / MetaBean (`ADR-011`) modules implemented (`optimisers/{OBEAN_SPEC.md,obean.py,evaluator.py,benchmarks.py,library.py,interface.py,meta_evolve.py,verify.py}`, `tools/optimiser_lineage.py`).
- [x] Wave Y snapshot schema (`18` Draft 2020-12 schemas) and deterministic re-export completed (`#110`: `public` 932K `sha256=92e8d166...`, `dev-fixtures` 983K `sha256=ed2af075...`, 43/43 collaboration+registry tests OK; embedded contracts, `task_index`, `optimiser_discovery`, `performance_evidence`).
- [ ] Wave E1 (`ADR-013`): executable challenge specs under `challenges/<ID>/v1/`, Maturity Levels `0–5` separated from `activation_status`, zero fake/placeholder `.sbean` files, offline research packages, and living `docs/BEAN_REQUIREMENTS.md`.
- [x] Upstream Bean & CuBeans Contributions Policy (`ADR-014`) recorded in `docs/ADR.md` and both `AGENTS.md` files.
- [ ] Upstream `fix/cbean-strict-hybrid-attr` branch + `docs/UPSTREAM_CONTRIBUTIONS.md` prepared locally (Agent 7; awaiting explicit founder approval before pushing or opening any upstream PR).
- [x] Zero-trust architecture docs (`docs/TRUST_MODEL.md`, `docs/TRUSTED_COMPUTING_BASE.md`, `docs/RECOVERY.md`) and `ADR-015`–`ADR-016` written (Wave ZT / Final Docs).
- [x] Core security/recovery/SBOM modules present on disk: `security/{fairness,instructions,privacy,roles}.py`, `transparency/recovery.py`, and `tools/sbom.py`.
- [x] P0 security remediation pushed and read-only CI green on both repos: `open-algorithm-agents@9394b99` (CI Run `52329931575`: `success`), `race-to-zero.github.io@51833fc` (CI Run `52329439730`: `success`); `deploy.yml` NOT triggered.
- [x] Wave Z website overhaul QA verified (`#151`: `160` pages built, `33/33` Vitest, `18/18` Playwright, `verify-dist` PASS, `245.9 KB / 500.0 KB` gzip-9).
- [x] `security/release_gates.py` (Stage 0–4 fail-closed gates), `tests/test_security_invariants.py` (15/15 OK), `docs/SECURITY_INVARIANTS.md`, `docs/SECURITY_ASSURANCE_MATRIX.md`, and reconciled `docs/SECURITY_READINESS_ASSESSMENT.md` (`#156`: `71/71` security/integrity tests, `8/8` rehearsal OK, 0 Critical / 5 High / 2 Medium / 6 Low-Info; `stage_0_static_website` = **`HOLD — AWAITING INDEPENDENT HUMAN SECURITY APPROVAL & FOUNDER APPROVAL`**, Stages 1–4 = **`BLOCK`**).
- [x] Wave FI-1 docs completed: `docs/FOUNDER_INDEPENDENCE.md`, updated `docs/GOVERNANCE.md`, `ADR-017`–`ADR-019`, updated `docs/RECOVERY.md` (containment runbooks + `SuspensionController`), and rule #9 in both `AGENTS.md` files (all automation remains disabled behind `AUTONOMOUS_*_ENABLED = False`).
- [x] Wave 1 autonomous data-only pipeline implemented offline behind disabled flags (`pipeline/{flags,policies,boundaries,abuse,reconciler,engine,network,scale_sim}.py`): primary acceptance `0.0258s`, 10k-submission sim `1.0816s` (~9,245/s), 30-day founder-absence sim `0.0455s`, and analytical `project_github_scale` projections (all synthetic offline evidence; zero live intake enabled).
- [x] Wave 2 detached release pipeline, isolation & interop implemented (awaiting `@security` Wave 3 audit & human sign-off): 4 canonical schemas (`dist-manifest`, `artifact-evidence`, `test-evidence`, `release-decision`), 12-case release conformance corpus (`challenges/corpus/release/`), `release-candidate.yml`, non-rebuilding `deploy.yml` (resolving `M-07`), `scripts/verify-release-approval.mjs` (`44/44` Vitest), `tests/test_cross_repo_release_integration.py`, disposable CPU sandbox (`security/sandbox.py`, `bwrap` + `systemd-run` cgroups v2), and lossless `.sbean` converter (`checkers/bean/convert.py`, flagging upstream `bean_gbean_v2` `i32 -> f32` bug @ `ef63e77`).
- [x] Phase 1 Wave 1–4 committed, pushed, and CI green on both repos: `open-algorithm-agents@a2a1fb9` (CI Run `52334386069`: `success`), `race-to-zero.github.io@37fbfc4` (CI Run `52334352992`: `success`); `release-candidate.yml` and `deploy.yml` NOT triggered; `stage_0_static_website` remains **`HOLD`**, Stages 1–4 **`BLOCK`**, all `AUTONOMOUS_*_ENABLED = False`.
- [x] Wave 3 independent security audit (`#169`: `110/110` targeted tests, `44/44` Vitest, `M-07` resolved; new `M-08` noting DSSE/Sigstore signature pinning via `gh attestation verify` recommended before live Stage 0 deploy).
- [x] Phase 2 Classical Algorithms backlog committed, pushed, and CI green on both repos: `open-algorithm-agents@fa67383` (CI Run `52335952807`: `success`, `284/284` Py 3.12.3, `51/51` Lean 4.14.0), `race-to-zero.github.io@6fbbd1a` (CI Run `52335927767`: `success`, `44/44` Vitest, `18/18` Playwright); `release-candidate.yml` and `deploy.yml` NOT triggered.
- [x] Phase 3E documentation completed: `docs/COVERAGE_AUDIT.md` (`120` → `113` unique proposals, 7 exact overlaps, `D05` `dStudent_logits` `35 → 36` vs `K07` HVP, evidence-backed maturity without circular Level 4 open-race requirement, 10 model-family coverage table, 360-family orientation bands, zero imported code/weights/datasets) and `ADR-021`.
- [x] Wave S1 engineering completed (awaiting final `@web-core` + `@security` + cross-repo CI): `P0.1`–`P0.4`, `P1.1` (real Lean `4.14.0` M03 proof replay `80 -> 48` as `RTZ-000002`, `0` founder actions), `P1.2`–`P1.3` (`security/reviewers.json` `rtz-reviewer-registry-v1` + `reviewer-registry.schema.json`), `L-09`, `L-10`, Lean `4.14.0` **`62` theorems**, `ML01`/`ML02`/`ML28`/`ML39` pilots, `120 → 113` expansion map + `D05` `requires_backward: true` (`36` backward races), and Wave S2 docs (`GOVERNANCE.md`, `FOUNDER_INDEPENDENCE.md` with verbatim `RSI@home` principle).
- [x] Wave S2/C1 engineering & docs completed (uncommitted/unpushed; zero DNS/`public/CNAME`/branch-protection mutations): two-commit `A` → `B` release lifecycle, `verify-cross-repo-provenance.mjs` (`cross_repo_provenance`), `M-08` `gh attestation verify` + SLSA v1 pinning, `L-08` `.pages-artifact/artifact.tar` parity, trusted `security/reviewers.json` (never PR `B`), `IsolationPolicy`/`IsolationReceipt` across 8 verification modules, pinned `lean-verification` CI job (`lean-4.14.0-linux.tar.zst`, SHA-256 `320f18e7...e450a`), canonical `https://racetozero.dev/` centralised in `site-origin.mjs` + `site_origin.py`, tool-free homepage (`"Paste this into your AI chat. Bring back eight numbers."`), `/rsi-at-home/`, Phase 3D `120 → 113` UI (`36` backward races), and `ADR-022`.
- [ ] Live read-only branch-protection gaps awaiting founder action (do NOT mutate without approval): `open-algorithm-agents` missing required checks `"Cross-repo release integration"` & `"Lean 4.14.0 formal verification"`; both repos currently `required_approving_review_count: 1`, `enforce_admins: false`, `required_signatures: false`.
- [ ] `https://racetozero.dev/` cutover held on DNS verification, GitHub Pages HTTPS certificate provisioning, and Stage 0 approval (`public/CNAME` NOT created).
- [x] Push 2 consolidated & CI green: `open-algorithm-agents@bb45172` (CI Run `52348930517`: **4/4 jobs `success`**, incl. live sandboxed `Lean 4.14.0 formal verification`) and `race-to-zero.github.io@6ad0ee2` (PR #1 merged, CI Run `52347121590`: `success`); `release-candidate.yml` and `deploy.yml` NOT triggered; `public/CNAME` absent.
- [x] Combined Community + Continuity wave pushed & CI green: `open-algorithm-agents@a5dda95` (CI Run `52353101139`: **4/4 jobs `success`**) and `race-to-zero.github.io@e76733f` (CI Run `52352848206`: `success`); `release-candidate.yml` & `deploy.yml` NOT triggered; `public/CNAME` absent.
- [x] Consolidation wave pushed & CI green: `open-algorithm-agents@d86072d` (CI Run `52358319546`: **4/4 jobs `success`**) and `race-to-zero.github.io@59c2404` (CI Run `52358048346`: `success`); `release-candidate.yml` & `deploy.yml` NOT triggered; `public/CNAME` absent.
- [x] P0/P1 audit fixes pushed & CI green: `open-algorithm-agents@6fc8025` (CI Run `52362451635`: **4/4 jobs `success`**) and `race-to-zero.github.io@fb69a6d` (CI Run `52362181738`: `success`).
- [x] Wave 4a docs updated (System-Wide Consolidation): `docs/FOUNDER_LAUNCH_GUIDE.md` (`sole_founder_dispatch_and_commit` Stage 0 runbook + optional `pr_review_approval`), `docs/GOVERNANCE.md` (`14`-op `security/approval_policy.py` matrix + 5 distinct release evidence types), `docs/FOUNDER_INDEPENDENCE.md` (`approval_policy_mismatch` + graduation path), `docs/PROJECT_CONTINUITY.md` (strict null-free `explicit_null_evidence:*` / `missing_affirmative_evidence:*` model, `descendant_revalidated`, `assert_replay_invariants()`, `30`-case parity), and `ADR-023`/`ADR-024` amendments.
- [ ] System-Wide Consolidation wave pending final QA & push: explicit `null` `0/0/0` scoring fix, `descendant_revalidated`, `assert_replay_invariants()`, `sole_founder_dispatch_and_commit`, 14-op `approval_policy.py`, all-144-family `/join/` validator flows, real non-empty exported snapshot build E2E, `51/51` CI test modules, `37` schemas.
- [ ] Outstanding infrastructure (`security/approval_policy.json`): Independent human security reviewer (**None**), Mandatory Lean & cross-repo branch checks (**Missing**), GitHub Discussions (**Disabled**), Independent recovery mirrors (**0 provisioned**), Offline recovery (**1/5 tiers operational locally**), Benchmark licence clearance (**8 families pending legal review**).
- [ ] Disposable offline checker runner with signed receipt generation and independent replay CLI.

## Milestone 4: Static website (`race-to-zero.github.io`) & accessibility QA

- [x] Standalone `/practice/` route removed (`src/pages/practice/index.astro`, `src/components/PracticeArena.astro`, and `dist/practice` absent).
- [ ] `/agent.txt` and `/races/<id>/agent.txt` plain-text endpoints, `/leaderboard/`, `/contributors/<handle>/`, and `/contributors/profile/` reviewed, tested, and committed (present in working tree / `dist/`).
- [ ] `/verify/` public transparency verification route built, tested, and verified with the four distinct dimensions and authenticated benchmark disclaimer.
- [ ] Landing page `/` and all routes (`/`, `/races/`, `/races/<id>/`, `/join/`, `/entries/`, `/entries/<id>/`, `/leaderboard/`, `/log/`, `/results/`, `/contributors/`, `/contributors/profile/`, `/contributors/<handle>/`, `/verify/`, `/how/`, `/rules/`, `/safety/`, `404.html`, `sitemap.xml`) pass full QA.
- [ ] `npm run sync-snapshot`, `npm run typecheck`, `npm test`, `npm run build` (including `verify-dist.mjs` gzip < 500 KB check and `dist/practice` absence check), and `npm run test:e2e` verified cleanly on final commit.
- [ ] Responsive & accessibility QA sign-off: 320 px, 390×844, 1440×900, 200% zoom, keyboard-only navigation, reduced motion, no-JS root puzzle read, clipboard failure fallback, empty states, and dev-fixture exclusion from `dist/`.
- [ ] Five-newcomer usability check completed and recorded (do not claim passed before running).

## Milestone 5: GPU benchmark harness, safety gates & launch readiness

- [x] Benchmark scaffolding (`bench/{controller,gates,manifest,protocol,suites}.py`) and security/governance docs (`CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `DATA_POLICY.md`, `THIRD_PARTY_NOTICES.md`, `docs/{THREAT_MODEL,INCIDENT_RUNBOOK,OPERATOR_SECURITY_CHECKLIST,FOUNDER_LAUNCH_GUIDE}.md`, `.github/ISSUE_TEMPLATE/{config,plan,propose-challenge}.yml`) committed in `f37667d`.
- [ ] Isolated builder and restricted GPU benchmark harness verified end-to-end with paired protocol (10 warm-ups, 30 paired blocks, randomised order, synchronised CUDA events + host timer, L2 rotation for GEMV, full forward+backward timing).
- [ ] Reference accuracy checks (random, extreme, boundary, NaN/subnormal, zero-threshold, tails, gradients dQ/dK/dV and dX/dW, input mutation, held-out confirmation shapes).
- [ ] Emergency stop, host quarantine, manifest revocation, daily cap enforcement (proposed 2 GPU-h/day ceiling), and rollback rehearsal.
- [ ] Manual read-only intake CLI tested against real GitHub Issue form payloads; confirm blank issues disabled and private security advisories enabled on GitHub settings.
- [ ] Rehearse two owners, two slots per owner, rename, recycled handle, forged agent label, stale parent, edited comment, self-replication block, hostile free text in handoff prompt, split-batch credit, and withdrawal replay.
- [ ] Real GPU baseline + candidate runs completed for A01, M01, and M02 by approved operator (zero fabricated numbers).
- [ ] Independent second operator replication completed for any "reproduced" timing claim.
- [ ] Two independent human reviewers sign off trusted execution, verification, scoring, and release.
- [ ] Explicit founder approval obtained for (a) publishing practice site and (b) separately opening any competitive race.
