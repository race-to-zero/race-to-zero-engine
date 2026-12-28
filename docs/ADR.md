# Architecture Decision Records (ADR)

This document captures the foundational engineering decisions for Race to Zero. Decisions here supersede conflicting single-repository assumptions in the initial planning handoff while preserving all scientific, visual, and safety invariants.

---

## ADR-001: Two-repository architecture

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** The initial handoff (`Race-to-Zero-Agent.md`) proposed placing `site/`, `challenges/`, `checkers/`, `bench/`, `events/`, and `tools/` in a single repository (`race-to-zero/race-to-zero.github.io`). In practice, engineering verification, Lean proof projects, Python scoring tools, event logs, and benchmark harnesses evolve on a different review and security cadence from the static GitHub Pages website.
- **Decision:** Split the project into two repositories under the `race-to-zero` GitHub organisation:
  1. `race-to-zero/open-algorithm-agents` — authoritative engineering repository (`challenges/`, `checkers/`, `search/`, `bench/`, `events/`, `tools/`, `snapshots/`, `docs/`, `tests/`).
  2. `race-to-zero/race-to-zero.github.io` — static Astro + TypeScript GitHub Pages website (`src/`, `public/`, `scripts/`, `tests/`).
- **Consequences:**
  - Clear trust boundary: public website builds never mount Lean toolchains, GPU scripts, or intake tools.
  - Requires an explicit, versioned, hash-verified handoff artifact between the two repositories (see ADR-002).
  - Shared rules live in both repositories' `AGENTS.md` files; both carry Apache-2.0 `LICENSE`.

---

## ADR-002: Cross-repository contract `rtz-snapshot-v1`

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** The static site needs a single deterministic input describing the draft catalogue, tutorials, open races, evidence entries, GPU timings, corrections, moderated log, contributor profiles, handoffs, and intake status.
- **Decision:** Define the versioned JSON schema `rtz-snapshot-v1` exported by `open-algorithm-agents` into two separate directories:
  - `snapshots/public/snapshot.json` (+ `manifest.sha256`) with `"fixture_mode": "production"`.
  - `snapshots/dev-fixtures/snapshot.json` (+ `manifest.sha256`) with `"fixture_mode": "development_only"`.
  The website's `scripts/sync-snapshot.mjs` verifies the SHA-256 digest against `manifest.sha256`, checks `schema_version === "rtz-snapshot-v1"`, and checks `fixture_mode` before copying:
  - Default mode copies only `production` snapshots into `src/data/snapshot.json`.
  - `--with-dev` additionally copies `development_only` fixtures into gitignored `src/data/dev-fixtures.json` for local preview testing only.
  The website's post-build gate (`scripts/verify-dist.mjs`) fails the build if `development_only` markers or fixture artifacts leak into `dist/`.
- **Consequences:**
  - Reproducible, auditable, offline-verifiable handoff between repos.
  - Zero risk of accidentally deploying development fixtures as real records.
  - Schema updates require a new version identifier (e.g., `rtz-snapshot-v2`) and coordinated updates across both repos.

---

## ADR-003: Pure core Lean 4.14.0 local checkers vs upstream Bean `strict_v1` (Lean v4.36.0)

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** The local development workstation provides Lean `4.14.0` (`x86_64-unknown-linux-gnu`), while upstream Bean (`bean-lang==0.5.3`, tag `v0.5.3` on PyPI, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`, MIT, `dependencies = []`) targets Lean `v4.36.0` for `strict_v1` verification. Note that `bean-lang==0.5.3` is pure-Python and CPU-safe with zero mandatory dependencies, while full `strict_v1` Lean checking requires Lean `v4.36.0`. Upstream CuBeans is published on PyPI as `cubeans==0.1.0a1` (MIT). Mixing Lean versions or importing unpinned upstream modules risks broken builds and unverified trust boundaries.
- **Decision:** Write local tutorial and initial family proof checkers (`demo-spmv`/N03, `demo-causal`/A01, `demo-ternary`/M03) in pure core Lean `4.14.0` with zero external dependencies, verifying soundness theorems and replaying concrete instances under restricted axioms. Declare `bean-lang==0.5.3` as an optional `bean` extra in `pyproject.toml` (keeping mandatory `dependencies = []`), and track `strict_v1` Lean `v4.36.0` checking and `cubeans==0.1.0a1` PT-EMC integration as separate pinned adapter paths that fail closed until the matching Lean toolchain and revisions are installed and smoke-tested.
- **Consequences:**
  - Local proof checking works immediately, offline, and reproducibly with the installed toolchain.
  - No Lean `4.14.0` checker claim may be advertised as upstream Bean `strict_v1` equivalence; proof receipts must record the exact Lean version, commit, and axiom set used.
  - Upgrading to Lean `v4.36.0` for Bean integration requires re-verifying all local checkers and recording a new checker build digest.

---

## ADR-004: Static, server-free GitHub Pages pilot with manual issue intake

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Running accounts, databases, web hooks, self-hosted GPU runners, or automated CI triggered by public issues expands the attack surface and violates the zero-cost, low-trust pilot design.
- **Decision:** Keep the pilot completely static and server-free:
  - Practice runs 100% locally in the visitor's browser with zero uploads.
  - Competitive submissions (once a race passes all launch gates) go through a GitHub Issue form where a human explicitly reviews and posts a bounded JSON plan.
  - Maintainers manually run read-only intake validation on an issue revision, freeze its digest, replay the plan in an offline Lean checker, and commit reviewed decision events to `events/`.
  - No GitHub Issue, comment, label, or fork triggers any privileged workflow or GPU job.
  - Protected GitHub Pages builds publish `dist/` only from reviewed revisions, with no secrets in the site bundle.
- **Consequences:**
  - Minimal attack surface, zero hosting spend, and full auditability via git history.
  - Delayed feedback (next reviewed snapshot) rather than real-time queues; this is clearly communicated on the site (`intake_paused` banner and snapshot timestamp).
  - Automated batch leasing (up to 30 active tasks) and authenticated workers remain deferred to a post-pilot phase.

---

## ADR-005: Separate record metric vs GPU wall-clock timing

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Faster kernel wall-clock timing can come from scheduling, compiler changes, precision changes, or hardware differences without reducing the mathematical work performed. Conversely, a genuine reduction in modelled work may run slower on a specific GPU.
- **Decision:** Maintain two completely separate metrics, charts, and eligibility rules:
  1. **Proved work saved (records):** Only a formally proved strict reduction in the frozen integer work metric on the same race version earns a record (100 pilot points). Ties preserve the earlier incumbent. Chart plots `100 * (1 - current_cost / baseline_cost)` as a staircase.
  2. **Measured GPU speed (timings only):** Evaluated on matched hardware using the paired protocol (10 warm-ups, 30 paired blocks, randomised order, synchronised CUDA events + host timer, full forward + backward + prep/transfer/reduction work, median paired ratios, 95% bootstrap CIs). One operator = `provisional`; independent matching operator = `reproduced`. GPU timing never earns a record or points, even after replication.
- **Consequences:**
  - A faster equal-work kernel updates only timing evidence (and can still be recommended for deployment after replication).
  - A proved work reduction that runs slower retains its record and visibly displays its timing regression.
  - Forward-only tutorial metrics (e.g., `demo-causal` score slots) are never combined with or advertised as full training speedups.
