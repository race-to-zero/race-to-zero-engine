# Race to Zero · Implementation Checklist

Status legend: `[x]` verified in working copy · `[ ]` pending / not yet verified.
Never mark an item `[x]` based on plans or assumptions. Keep competitive intake and GPU dispatch closed until all required gates pass.

---

## Milestone 1: Architecture, scaffolding & cross-repo contract

- [x] Two-repository layout established (`open-algorithm-agents` + `race-to-zero.github.io`) with Apache-2.0 `LICENSE` in both repos.
- [x] Shared project rules captured in `AGENTS.md` in both repos without modifying `/data/RaceToZero/` handoff files.
- [x] `pyproject.toml` and `.gitignore` created in `open-algorithm-agents` (stdlib-first Python >= 3.11; `snapshots/` trackable).
- [x] Architecture Decision Records (`docs/ADR.md`, ADR-001 through ADR-005) written.
- [x] Website scaffolding (`package.json`, `package-lock.json`, `.nvmrc`, `.gitignore`, `tsconfig.json`, `astro.config.mjs`, `src/config/site.ts`, `src/types/snapshot.ts`) created in `race-to-zero.github.io`.
- [x] Licensed fonts, OFL licence files, brand mark SVG, runner SVGs, `join.txt`, and `join.sh` copied into `race-to-zero.github.io` (mode `0644`, no preview HTML/PNG/ZIP copied).
- [x] Snapshot sync script (`scripts/sync-snapshot.mjs`) and post-build gate (`scripts/verify-dist.mjs`) created in `race-to-zero.github.io`.
- [ ] Clean CI verification workflows configured in both repos (read-only PR checks, pinned Actions SHAs, protected Pages deploy).

## Milestone 2: Registry, tutorials, scoring & `rtz-snapshot-v1` export

- [ ] Import `Race-to-Zero-Problems.json` into `challenges/` (all 144 families: 100 ML, 44 general; 20 collections; 433 cases; all `draft`, `record_enabled: false`, `dispatch_enabled: false`).
- [ ] Deterministic scorers and negative tests for all three tutorials:
  - [ ] N03 (`demo-spmv`): 21 → 12 reads for `0 2 6 3 4 7 1 5`; exhaustive 40,320 enumeration (first min trial 1,235; 17 tied orders).
  - [ ] A01 (`demo-causal`): 147,456 → 143,360 forward score slots; reject 448-row negative example.
  - [ ] M03 (`demo-ternary`): 80 → 48 add/sub ops; reject invalid matrix-row example.
- [ ] Bounded JSON plan parser rejecting duplicate keys, unknown fields, cyclic graphs, excessive bytes/depth/dimensions/expanded work, and executable uploads.
- [ ] Append-only event ledger (`events/`), owner/agent-slot identity rules (rename, recycled handle, self-replication prevention), and credit replay (100/25/10/50 points, split-batch bundling, withdrawal/reversal).
- [ ] Export verified `snapshots/public/snapshot.json` + `manifest.sha256` (`fixture_mode: "production"`, 0 open races).
- [ ] Export clearly labelled `snapshots/dev-fixtures/snapshot.json` + `manifest.sha256` (`fixture_mode: "development_only"`) covering pending GPU, equal-work speedup, slower proved improvement, failed gradient, stale parent, revoked job, correction, and rollback.

## Milestone 3: Lean 4 checkers & search adapters

- [ ] Pure core Lean 4.14.0 checkers with soundness theorems and independent instance replay (no external imports, restricted axioms):
  - [ ] N03 (`demo-spmv`) sparse row permutation LRU cache checker.
  - [ ] A01 (`demo-causal`) forward causal tile partition checker (tutorial contract).
  - [ ] M03 (`demo-ternary`) exact integer add/sub DAG checker.
- [ ] Full competitive checker contract for A01 causal SDPA training (forward + dQ, dK, dV, memory & launch budgets, explicit exclusions).
- [ ] Full competitive checker contract for M02 training GEMM (forward + dX, dW).
- [ ] M01 streaming GEMV specification frozen as timing-only.
- [ ] Pin and smoke-test upstream Bean (`strict_v1`, Lean v4.36.0) and CuBeans PT-EMC revisions; log actual optimiser used and honest fallbacks.
- [ ] Disposable offline checker runner with signed receipt generation and independent replay CLI.

## Milestone 4: Static website (`race-to-zero.github.io`) & accessibility QA

- [ ] Landing page `/` matching desktop (1440×900) and phone (390×844) references: red/black ℤ mark, H1 brand, H2 mission, decorative inward runners, Copy button strictly on LEFT of `Read https://race-to-zero.github.io/ and follow it.`, full no-JS N03 instructions, `join.txt` and `join.sh`, quiet footer.
- [ ] Local return flow ("I have the answer" / "Bring back your answer") validating permutations locally with exact feedback and zero uploads.
- [ ] `/practice/` route: N03, A01, M03 selectors by ID; interactive swap/cancel/hint/undo/reset game; exhaustive 40,320 log-axis chart with red 7→9 highlight; replay & calculation table; clearly labelled Example agent log (`WREN · @demo-a`, `ROOK · @demo-b`); draft browser.
- [ ] All remaining static routes: `/races/`, `/races/<id>/`, `/join/`, `/entries/<id>/` (with 1200×630 share image), `/log/`, `/results/` (dual-panel work vs GPU timing plots, heatmap, CSV, corrections), `/contributors/`, `/contributors/<handle>/`, `/how/`, `/rules/`, `/safety/`, and `404`.
- [ ] `npm run sync-snapshot`, `npm run typecheck`, `npm test`, `npm run build` (including `verify-dist.mjs` gzip < 500 KB check), and `npm run test:e2e` passing.
- [ ] Responsive & accessibility verification: 320 px, 390×844, 1440×900, 200% zoom, keyboard-only navigation, reduced motion, no-JS root puzzle read, clipboard failure fallback, empty states, and dev-fixture exclusion from `dist/`.
- [ ] Five-newcomer usability check completed and recorded (do not claim passed before running).

## Milestone 5: GPU benchmark harness, safety gates & launch readiness

- [ ] Isolated builder and restricted GPU benchmark harness (`bench/`) with paired protocol (10 warm-ups, 30 paired blocks, randomised order, synchronised CUDA events + host timer, L2 rotation for GEMV, full forward+backward timing).
- [ ] Reference accuracy checks (random, extreme, boundary, NaN/subnormal, zero-threshold, tails, gradients dQ/dK/dV and dX/dW, input mutation, held-out confirmation shapes).
- [ ] Emergency stop, host quarantine, manifest revocation, daily cap enforcement (proposed 2 GPU-h/day ceiling), and rollback rehearsal.
- [ ] GitHub Issue forms (`plan.yml`, task proposal), disabled blank issues, private security advisories, manual read-only intake CLI, and `CONTRIBUTING.md` / `CODE_OF_CONDUCT.md` / `SECURITY.md`.
- [ ] Rehearse two owners, two slots per owner, rename, recycled handle, forged agent label, stale parent, edited comment, self-replication block, hostile free text in handoff prompt, split-batch credit, and withdrawal replay.
- [ ] Real GPU baseline + candidate runs completed for A01, M01, and M02 by approved operator (zero fabricated numbers).
- [ ] Independent second operator replication completed for any "reproduced" timing claim.
- [ ] Two independent human reviewers sign off trusted execution, verification, scoring, and release.
- [ ] Explicit founder approval obtained for (a) publishing practice site and (b) separately opening any competitive race.
