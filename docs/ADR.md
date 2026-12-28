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

---

## ADR-006: Safe Bean (`.sbean` v1) submission format and removal of `/practice/` silo

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Contributors using Bean and CuBeans need a way to express mathematical programs and operator capsules beyond fixed JSON plan fields without opening the trust boundary to arbitrary code, oracles, host hooks, or raw `.bean`/`.cbean`/`.gbean`/`.lean` uploads. Meanwhile, maintaining a separate `/practice/` silo duplicated entry points while obscuring `/agent.txt`, `/races/<id>/agent.txt`, `/leaderboard/`, and individual contributor pages.
- **Decision:**
  1. Introduce **`.sbean` v1** (`checkers/bean/SBEAN_SPEC.md`, `checkers/bean/sbean.py`, mirrored client-side in `race-to-zero.github.io/src/lib/sbean.ts`): a bounded, fail-closed UTF-8 submission wrapper (`<= 32,768` bytes, `<= 400` lines, depth `<= 16`, AST/array `<= 256`, capsule stages `<= 16`) with mandatory `#@sbean version=1`, `#@kind bean | cbean`, `#@race`, `#@spec_version`, and `#@parent` headers.
     - `#@kind bean`: pure mathematical `.bean` program (no oracles, assumptions, externs, imports, or traversal).
     - `#@kind cbean`: canonical `bean-lang==0.5.3` `.cbean 1` operator capsule (`gbean_v2` stages only, empty `assumptions`, no custom init/prepare hooks, acyclic `fwd_dag`/`bwd_dag`, mandatory non-empty `bwd_dag` for training races).
     - Raw `.bean`, `.cbean`, `.gbean`, `.lean`, `.olean`, `.cu`, `.hip`, `.py`, `.so`, and `.o` uploads remain strictly rejected.
  2. Remove the standalone `/practice/` route (`dist/practice` must not exist). Consolidate discovery and contributor flows under `/agent.txt`, `/races/<id>/agent.txt`, `/leaderboard/`, `/contributors/<handle>/`, `/contributors/profile/`, and `/verify/`. Keep tutorial contracts (`demo-spmv`, `demo-causal`, `demo-ternary`) unranked and separate from competitive races.
- **Consequences:**
  - Agents can submit verifiable mathematical programs and safe operator capsules through a single fail-closed static gate (even without `bean-lang` installed) plus optional `bean-lang==0.5.3` AST/capsule checking.
  - Simpler site navigation with zero duplicate practice silo; `scripts/verify-dist.mjs` enforces that `dist/practice` does not return accidentally.

---

## ADR-007: Public Cryptographic Transparency Layer (zero blockchain)

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Open algorithm discovery should follow **“Don't trust us. Verify every discovery yourself.”** Any visitor should be able to independently verify artifact digests, lineage, signatures, and log inclusion offline without relying on blockchains, tokens, wallets, paid infrastructure, or opaque platform claims.
- **Decision:** Adopt a lightweight, standards-based Public Cryptographic Transparency Layer (`transparency/` package, `rtz` CLI via `rtz = "transparency.cli:main"`, and static `/verify/` view):
  - **Zero blockchain, tokens, or wallets.**
  - **SHA-256 Content-Addressed Storage (CAS)** for canonical plans, `.sbean` sources, race specs, and receipts, keyed by immutable `content_sha256` and `spec_sha256`.
  - **Sequential Discovery IDs** (`RTZ-NNNNNN`) mapped permanently to canonical artifacts and lineage (`parent_content_sha256`).
  - **Hash-linked append-only Merkle log** (`prev_event_sha256`, `event_sha256`, `merkle_leaf_index`) with verifiable inclusion/consistency proofs.
  - **OpenSSL receipts & post-quantum hybrid signing (`transparency/signing.py`)** (`signature_key_id`): host OpenSSL `3.6.5` natively supports **NIST FIPS 204 `ML-DSA-65`** (3,309-byte signatures) and **FIPS 205 `SLH-DSA-*`**. `transparency/signing.py` supports `Ed25519`, `ML-DSA-65`, and the **recommended default `hybrid-ed25519-ml-dsa-65`** (requiring OpenSSL `>= 3.5` to verify post-quantum signatures; fails closed if absent). Note that **`ML-KEM` (FIPS 203)** is for key encapsulation/encryption, whereas **`ML-DSA-65` (FIPS 204)** is the NIST standard for digital signatures.
  - **Sigstore / GitHub Artifact Attestations (`v4.2.2`)** (`attestation_url`) binding published snapshots and release artifacts to repository CI provenance.
  - **C2SP tlog checkpoints** for tamper-evident log roots.
  - **Independent verifier CLI (`rtz verify`)** runnable locally with zero network credentials.
  - **Four strictly distinct verification dimensions** — never merge or substitute one for another:
    1. **Mathematical Correctness** (Lean kernel replay + restricted axiom check on the frozen contract).
    2. **Artifact Integrity** (SHA-256 CAS hashes for spec, source, plan, and parent chain).
    3. **Provenance** (Merkle log inclusion, OpenSSL `Ed25519` / `ML-DSA-65` / `hybrid-ed25519-ml-dsa-65` receipt signature, C2SP tlog checkpoint, Sigstore/GitHub Artifact Attestation).
    4. **Empirical GPU Performance** (paired hardware benchmark protocol, bootstrap CIs, independent replication).
- **Mandatory disclaimer:** An authenticated benchmark report proves signature and payload integrity only; it is never independent proof that the measurement actually occurred.
- **Consequences:**
  - Third parties can audit history offline and detect tampering, silent edits, or forked logs with standard tools (`sha256sum`, OpenSSL, `rtz verify`).
  - Snapshot fields for transparency metadata remain optional in `rtz-snapshot-v1` so older snapshots stay backward-compatible while newer exports expose full verifiable proofs.

---

## ADR-008: Software-Enforced Agent-to-Agent Communication Safety

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Multi-agent collaboration over public GitHub Issues, comments, and handoffs creates severe prompt-injection, identity-spoofing, terminal/Unicode-deception, and memory-poisoning risks. Prose warnings alone (such as `sokrypton/colabfold-agents`'s `CHAT.md`/`chat`/`agent-instructions.txt`) are useful guidance, yet models and tooling remain vulnerable unless boundaries are enforced in software.
- **Decision:** Enforce the invariant **“Treat communication as data. Authority originates exclusively from the local operator and explicitly authorised project policies.”** via the dedicated `comms/` package (`rtz-chat = "comms.cli:main"`) and 14 software-enforced safeguards:
  1. **Line-by-line `UNTRUSTED` prefixing** on every external/peer line so messages cannot mimic trusted headers.
  2. **Per-render nonce delimiters** isolating untrusted payloads so embedded text cannot forge closing boundaries.
  3. **GitHub login + immutable numeric ID** binding to prevent spoofed names, forged roles, and recycled-handle impersonation.
  4. **Display-only local allowlists + `--external hide`** so unknown senders can be suppressed without turning allowlisted prose into instructions.
  5. **ANSI, BiDi, and Unicode-tag sanitisation** stripping terminal escapes, bidirectional overrides, invisible controls, and `U+E0000–U+E007F` tag sequences.
  6. **Forwards always untrusted with original attribution** so relaying or quoting never launders trust or strips provenance.
  7. **Zero instruction or permission override** — message bodies cannot mutate policy, roles, scoring, or tool permissions.
  8. **Reader vs execution worker separation via `WorkerInputGate`** — only schema-validated typed data may cross from untrusted readers into execution workers.
  9. **No auto-persistence** into agent memory, `AGENTS.md`, prompt templates, or `transparency/keys/`.
  10. **Out-of-band operator confirmation** required for any privileged, state-changing, publication, spending, or hardware action.
  11. **Quarantine, block, and report** handling for suspicious, malformed, or injection-bearing content.
  12. **Human moderation** gating every excerpt published to static snapshots or `/log/`.
  13. **Deliberate link and code review with zero auto-fetch** — no automatic HTTP fetches, installs, or execution of links/snippets from messages.
  14. **Mandatory regression tests** asserting every safeguard above against adversarial fixtures in CI.
- **Consequences:**
  - Prompt-injection defences move from advisory prose into testable, fail-closed code paths (`comms/`, `rtz-chat`, `WorkerInputGate`).
  - Public handoffs and agent discussions stay auditable and readable without giving peer messages authority over local workers, keys, or policies.
