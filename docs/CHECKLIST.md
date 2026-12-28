# Race to Zero · Implementation Checklist

Status legend: `[x]` verified in working copy · `[ ]` pending / not yet verified.
Never mark an item `[x]` based on plans or assumptions. Keep competitive intake and GPU dispatch closed until all required gates pass.

---

## Milestone 1: Architecture, scaffolding & cross-repo contract

- [x] Two-repository layout established (`open-algorithm-agents` + `race-to-zero.github.io`) with Apache-2.0 `LICENSE` in both repos.
- [x] Shared project rules captured in `AGENTS.md` in both repos without modifying `/data/RaceToZero/` handoff files.
- [x] `pyproject.toml` and `.gitignore` created in `open-algorithm-agents` (stdlib-first Python >= 3.11; `snapshots/` trackable; `transparency*` package discovery and `rtz = "transparency.cli:main"` script declared).
- [x] Architecture Decision Records (`docs/ADR.md`, ADR-001 through ADR-007) written, covering `.sbean` v1, removal of `/practice/`, and the Public Cryptographic Transparency Layer.
- [x] Website scaffolding (`package.json`, `package-lock.json`, `.nvmrc`, `.gitignore`, `tsconfig.json`, `astro.config.mjs`, `src/config/site.ts`, `src/types/snapshot.ts`) created in `race-to-zero.github.io`.
- [x] Licensed fonts, OFL licence files, brand mark SVG, runner SVGs, `join.txt`, and `join.sh` copied into `race-to-zero.github.io` (mode `0644`, no preview HTML/PNG/ZIP copied).
- [x] Snapshot sync script (`scripts/sync-snapshot.mjs`) and post-build gate (`scripts/verify-dist.mjs`, enforcing absence of `dist/practice`) updated in `race-to-zero.github.io`.
- [x] Initial `open-algorithm-agents` commits pushed (`f37667d`, `2584b60` Bean `0.5.3` pinned fail-closed, `e1df6fb` CI test fix + initial CODEOWNER).
- [x] Initial `race-to-zero.github.io` commits pushed (`418c3d0`, `8422d1a`, `f230d4d` adding leaderboard, contributors hub, results charts, and homepage showcase).
- [ ] Read-only PR CI workflow and protected Pages deploy workflow (pinned Actions SHAs) verified on final release commits.

## Milestone 2: Registry, tutorials, scoring & `rtz-snapshot-v1` export

- [x] Registry (`challenges/registry/problems.json`), validator, schemas, and draft/tutorial specs committed in `f37667d` (144 families: 100 ML, 44 general; 20 collections; 433 cases; all `draft`, `record_enabled: false`, `dispatch_enabled: false`).
- [ ] Confirm full test suite pass on clean checkout (including `.sbean` v1 and transparency tests):
  - [ ] N03 (`demo-spmv`): 21 → 12 reads for `0 2 6 3 4 7 1 5`; exhaustive 40,320 enumeration (first min trial 1,235; 17 tied orders).
  - [ ] A01 (`demo-causal`): 147,456 → 143,360 forward score slots; reject 448-row negative example.
  - [ ] M03 (`demo-ternary`): 80 → 48 add/sub ops; reject invalid matrix-row example.
- [x] Intake validator (`tools/intake.py`), scoring engine (`tools/scoring.py`), identity module (`tools/identity.py`), handoff module (`tools/handoff.py`), and snapshot exporter (`tools/export_snapshot.py`) committed in `f37667d`.
- [x] `snapshots/public/snapshot.json` (+ `manifest.sha256`, `fixture_mode: "production"`) and `snapshots/dev-fixtures/snapshot.json` (+ `manifest.sha256`, `fixture_mode: "development_only"`) generated and committed in `f37667d`.

## Milestone 3: Lean 4 checkers, `.sbean` v1 & transparency layer

- [x] Pure core Lean 4.14.0 checker sources committed in `f37667d` (`checkers/lean/RaceToZero/{N03,A01Tutorial,A01Training,M03,AxiomCheck}.lean` and `checkers/lean/check_axioms.py`).
- [ ] Confirm local `lake build` and axiom checks for N03 (`demo-spmv`), A01 tutorial (`demo-causal`), A01 training (`A01Training.lean`), and M03 (`demo-ternary`).
- [ ] Full competitive checker review and freeze for A01 causal SDPA training (forward + dQ, dK, dV, memory & launch budgets, explicit exclusions).
- [ ] Full competitive checker contract for M02 training GEMM (forward + dX, dW).
- [ ] M01 streaming GEMV specification frozen as timing-only.
- [x] `bean-lang==0.5.3` pinned as optional extra in `pyproject.toml` (mandatory `dependencies = []`; MIT, pure-Python CPU-safe, tag `v0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) and integrated fail-closed on Lean version mismatch (`2584b60`).
- [ ] `.sbean` v1 (`bean` + `cbean`) spec and dual-side validators (`checkers/bean/SBEAN_SPEC.md`, `checkers/bean/sbean.py`, `src/lib/sbean.ts`) reviewed, tested, and committed.
- [ ] `strict_v1` Lean `v4.36.0` checking (host currently has `4.14.0`) and `cubeans==0.1.0a1` (MIT) PT-EMC adapter smoke-tested; log actual optimiser used and honest fallbacks.
- [ ] Public Cryptographic Transparency Layer (`transparency/` package, `rtz verify` CLI, SHA-256 CAS, `RTZ-NNNNNN` IDs, hash-linked append-only Merkle log, OpenSSL `Ed25519` / FIPS 204 `ML-DSA-65` / recommended default `hybrid-ed25519-ml-dsa-65` receipts, C2SP tlog checkpoints, Sigstore/GitHub Artifact Attestations `v4.2.2`, and snapshot metadata export) implemented, tested, and verified offline.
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
