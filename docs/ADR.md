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

---

## ADR-009: Maximum Decentralisation (GitHub-Only Mandatory Infrastructure & Three Modes)

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Mandatory central servers, databases, job queues, paid cloud GPUs, or blockchains raise operating costs, create single points of failure, and undermine independent auditability.
- **Decision:** Adopt **Maximum Decentralisation** as Founding Principle 1 (see [`docs/DECENTRALISED_ARCHITECTURE.md`](DECENTRALISED_ARCHITECTURE.md) and [`docs/GOVERNANCE.md`](GOVERNANCE.md)):
  - GitHub (Git history, static Pages, read-only Actions, manual Issues, future Releases for large immutable bundles) is the **only** mandatory infrastructure today—zero mandatory backend server, database, scheduler, cloud GPU, or blockchain.
  - All coordination is **pull-based** and cache-friendly (`ETag` / `If-None-Match`, compact `rtz-task-index-v1`, backoff, batched publication, no per-iteration issues/commits, graceful read-only operation during GitHub outages).
  - Separate three independent contribution modes: **`DISCOVER`** (permissionless), **`VERIFY`** (permissionless), and **`BENCHMARK`** (approved dedicated isolated hosts with asymmetric operator keys—never shared HMAC, never public self-hosted GPU runners).
  - Require forkability, independent mirrors, external C2SP checkpoint witnesses, and explicit founder-disappearance continuity procedures.
- **Consequences:**
  - Anyone can fork both repos under Apache-2.0, replay proofs, and reconstruct the entire site and leaderboard offline from public evidence.
  - Scale estimates at 100 / 1,000 / 10,000 / 100,000 participants plan explicitly for GitHub fair-use limits, CDN mirroring, and ledger epochs rather than assuming unlimited free hosting.

---

## ADR-010: Maximum Mathematical Expressiveness through The Bitter Lesson

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Overly rigid templates trap search inside human-prescribed recipes and prevent general discovery (Richard Sutton's Bitter Lesson). Conversely, granting raw arbitrary code execution breaks safety and reproducibility.
- **Decision:** Adopt **Maximum Expressiveness through The Bitter Lesson** as Founding Principle 2:
  - **Maximise mathematical freedom; minimise execution authority.** Every restriction on what a participant may *express* is an expensive design decision requiring an explicit safety, decidability, or soundness justification in the race contract (`challenges/contracts/races.json`).
  - Prefer **specifications over implementation recipes**, composable primitives, independent evidence, and scalable verification over handcrafted heuristics.
  - Separate **semantics** (`checkers/semantic.py`, Lean 4 kernel replay, frozen mathematical/gradient/numerical/cost contracts) from **syntax/representation** (bounded JSON plans, pure `#@kind bean` via the 28-node `ALLOWED_BEAN_AST_NODES` allowlist, safe `#@kind cbean` capsules).
  - Track **10 independent verification dimensions** (`checkers/pipeline.py`) and never collapse format validity, structural safety, math proof, gradient correctness, numerical checks, cost accounting, lowering, GPU timing, and replication into a single `verified: true` flag.
- **Consequences:**
  - New algorithmic ideas that fit a frozen contract remain expressible without uploading arbitrary kernels, hooks, externs, or vendor flags.
  - When an upstream library restriction blocks legitimate math (or has a defect, such as upstream `bean-lang==0.5.3` `cbean` `MegaHybridVerifyResult.tile_strict_v1_passed`), the gap is documented honestly rather than hidden behind a weakened gate.

---

## ADR-011: Level 2 Optimiser Discovery (RSI@home, `.sbean` v2 `#@kind opt`, Fair Empirical Benchmarking, & Bounded Recursive Self-Improvement)

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Algorithms discovered by search can depend as much on the *search procedure* as on the search space itself. Extending Race to Zero from tuning individual implementations and inventing new algorithms to discovering better optimisers (RSI@home) creates powerful leverage—but also opens severe risks: conflating empirical search speed with formally proved work records, reward-hacking benchmarks, unbounded recursive self-modification, and circular points farming.
- **Decision:** Recognise **three strictly distinct Levels of Discovery**, keep **`.obean` v1** as a compatible restricted Bean profile (never a new host language), and enforce fair empirical benchmarking plus bounded research-archive-only self-improvement:
  1. **Three Levels of Discovery:**
     - **Level 0 — Implementation discovery:** faster valid execution schedules or lowerings for a fixed algorithm (measured on matched hardware; timing only, no work record).
     - **Level 1 — Algorithm discovery:** new mathematical formulations or decompositions (`.sbean` v1 / bounded JSON plans) that strictly reduce the frozen integer work metric under Lean 4 kernel replay.
     - **Level 2 — Optimiser discovery (RSI@home):** search strategies, proposals, schedulers, and meta-optimisers expressed in **`.sbean` v2 (`#@kind opt`)** that find better valid Level 0/1 solutions faster or under tighter evaluation budgets.
  2. **`.obean` v1 is a restricted Bean profile (not a new host language):**
     - Kept strictly separate from **`.sbean` v1** (submitted algorithms/capsules).
     - Grants **one** separately reviewed, bounded capability—**`eval_objective`**—executed strictly through an immutable host harness under hard evaluation, wall-clock, memory, and seed caps.
     - No network, filesystem, shell, subprocess, dynamic import, oracle, hook, or mutation of evaluator code, limits, or permissions.
  3. **Fair empirical benchmarking & separate tracks:**
     - Use a **frozen NAUC normalisation** protocol across fixed benchmark suites, held-out confirmation tasks, and matched seeds/budgets.
     - Keep **evaluation-count track** (query/budget efficiency) strictly separate from **wall-clock track** (including optimiser overhead).
     - **Never conflate** (a) formally proved work-reduction records (Lean 4), (b) matched GPU wall-clock timings, and (c) empirical Level 2 optimiser benchmarks. Each stays on its own track, chart, and eligibility rule.
  4. **Anti-reward-hacking controls:**
     - Freeze task suites, normalisation bounds, and evaluator digests before search. Separate public development tasks from fresh held-out confirmation tasks; reject caching/lookup tables keyed by task ID, hidden side-channels, uncharged surrogate evaluations, cherry-picked seeds, or tampered timers.
     - Require reproducible replay across independent runs and publish negative results and regressions alongside wins.
  5. **Bounded recursive self-improvement (research archive only):**
     - A discovered optimiser may propose improved candidates into a **versioned research archive** only after human review and matched held-out benchmarking.
     - **Never self-deploying.** No optimiser may promote itself to canonical production, modify the evaluator, alter resource limits/caps, expand permissions, rotate keys, or spawn unbounded autonomous jobs.
  6. **Lineage attribution & non-monetary anti-gaming credit:**
     - Track non-monetary lineage links from a discovered optimiser to downstream Level 1 discoveries it helped produce, while strictly forbidding **circular credit** and **unbounded recursive point amplification** (credit stays bounded, deduplicated, human-reviewed, and separate from proved work records).
- **Consequences:**
  - Meta-search remains reproducible, inspectable, and comparable across fixed budgets without introducing an unrestricted plugin host language.
  - Self-improvement stays scientifically useful and safely boxed inside an auditable, human-gated research archive.

---

## ADR-012: Decentralised GPU Performance Verification & Computational Integrity

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** In a decentralised competition without trusted central cloud GPUs, signed timing reports alone cannot prove that a measurement occurred honestly, ran the exact submitted algorithm, or avoided collusion between operators. At the same time, formal work-reduction records (Lean 4) must remain strictly separate from empirical wall-clock performance.
- **Decision:** Adopt **“Contributors provide discoveries. Independent operators establish performance. Everyone can inspect the evidence.”** across six architectural rules (see [`docs/GPU_ATTESTATION_AND_TIMING.md`](GPU_ATTESTATION_AND_TIMING.md)):
  1. **10-step independent reconstruction from `.sbean`:** operators never run contributor-supplied binaries. Each approved host independently reconstructs the runnable artifact from the canonical `.sbean` source and frozen spec: (1) fetch canonical `.sbean` & spec digest, (2) verify static allowlists/bounds, (3) verify resource limits, (4) verify Lean/semantic proof receipt matches exact digest, (5) lower through pinned toolchain/template inside an isolated builder, (6) verify lowering/compiler hash, (7) execute accuracy & gradient checks against independent higher-precision reference on fresh confirmation inputs, (8) run paired randomised-order timing protocol (warm-ups, paired blocks, CUDA events + host timer, full fwd+bwd+prep/transfer/reduction), (9) attach device/driver/clock/power/calibration metadata & sign with operator's asymmetric key, (10) publish raw samples & receipt for public inspection.
  2. **T0–T3 evidence levels + 8 independent flags:** classify GPU timing evidence explicitly across four progressive tiers (never conflating them, and never treating hardware attestation as proof of elapsed-time integrity):
     - **T0 — Unmeasured / unverified:** declared workload or unvalidated claim; no accepted measurement.
     - **T1 — Provisional (single operator):** one approved isolated operator completed checks + paired protocol with an asymmetrically signed report.
     - **T2 — Independently reproduced:** at least two independent operators from distinct organisations reproduced the paired protocol on matching hardware configuration with agreeing CIs.
     - **T3 — Hardware-attested + reproduced *(optional future tier)*:** T2 independent replication **plus** hardware-backed attestation (e.g., SPDM/RIM/TEE/confidential VM) binding silicon/firmware/software layers. Still does **not** prove elapsed-time integrity alone.
     Track **8 independent flags** alongside the tier (never collapsed into one boolean): hardware identity verified, firmware attested, software digest attested, execution isolated (TEE/container), accuracy & gradients passed, paired protocol complete, calibration consistent, and independent org replication achieved.
  3. **Hardware-config-keyed non-pooled results:** index and plot measurements strictly by exact `(race_id, spec_version, gpu_model, precision, driver, toolchain, cache_policy)`. Never pool or average ratios across mismatched cards, precisions, or spec versions.
  4. **9-workload calibration as supplementary evidence:** run a small fixed 9-workload reference calibration suite to flag gross hardware substitution, clock anomalies, or thermal/driver drift. Calibration is **supplementary anomaly detection only**—never standalone proof of honesty.
  5. **Organisation-level collusion resistance & post-freeze assignment:** require independent replication from **distinct organisations / operators** (never two slots or accounts controlled by the same owner/org) and assign confirmation operators/fresh held-out seeds **after** candidate submission freeze so candidates cannot tune against the assigned verifier or confirmation inputs.
  6. **6-stage progressive evaluation funnel:** spend scarce GPU time only on candidates that clear cheap gates in order: (1) format/static `.sbean` gate, (2) resource/bound check, (3) semantic/Lean proof verification, (4) isolated build & lowering check, (5) accuracy/gradient + quick screening run on one approved host, (6) fresh confirmation + multi-org paired replication.
  7. **Strict separation preserved:** formally proved work-reduction records (Lean 4) stay completely separate from empirical GPU timing tiers (`T0–T3`) and from Level 2 empirical optimiser benchmarks (ADR-011). Zero purchasing, paid cloud, or external attestation service calls are enabled without explicit founder approval.
- **Consequences:**
  - Anyone can inspect the exact tier, flags, non-pooled hardware key, raw samples, and calibration context without guessing what "verified" means.
  - Consumer GPUs remain useful under honest `T1`/`T2` tiers without overstating attestation guarantees.

---

## ADR-013: Executable Challenge Specifications, Reference/Baseline/Incumbent Separation, Maturity Levels 0–5 & `.sbean` Ecosystem

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** A draft title and prose table entry cannot anchor automated discovery, proof replay, or fair benchmarking. Conversely, conflating a mathematical specification with a reference script—or confusing a baseline with the current incumbent or a spec's engineering maturity with whether a race is open—breaks scientific clarity and encourages fake placeholder `.sbean` files.
- **Decision:** Standardise executable challenge authoring around the motto **“SPECIFY THE MATHEMATICS. MAXIMISE THE SEARCH SPACE. VERIFY THE RESULT. MINIMISE THE COMPUTATIONAL COST.”**
  1. **Three distinct specification components:**
     - **Mathematical specification:** exact domain, inputs, outputs, required gradients, numerical contract, tolerances, and exclusions.
     - **Reference implementation:** trusted independent oracle used for accuracy/gradient checks (never the competition objective's ceiling).
     - **Optimisation objective:** single frozen integer work metric (or explicit `timing_only: true` with `unit: null`), budgets, and allowed expressiveness.
  2. **Reference vs Frozen Baseline vs Verified Incumbent:**
     - **Reference:** correctness truth for checking candidate outputs/gradients.
     - **Frozen baseline:** immutable starting plan/cost anchored at `spec_version` (`0%` savings origin on charts).
     - **Verified incumbent:** current best formally proved entry strictly beating the baseline (and prior incumbent) on the exact same `race_id` + `spec_version`.
  3. **Standardised `challenges/<ID>/v1/` layout:** group each promoted challenge version self-containedly (mathematical contract/spec, deterministic generator/inputs, reference, frozen baseline, valid `.sbean` examples when expressible, negative counterexamples, checker/scorer wiring, and offline research notes) without overwriting prior frozen versions.
  4. **Maturity Levels `0–5` strictly separated from operational `activation_status`:**
     - **Level 0 — Draft proposal:** catalogue entry only (title, cases, proposed work unit).
     - **Level 1 — Structured contract:** typed `races.json` entry (`accepted_kinds`, `requires_backward`, numerical/resource limits, work metric).
     - **Level 2 — Executable reference & negative tests:** deterministic inputs, reference outputs/gradients, and failing counterexamples.
     - **Level 3 — Checked baseline & scorer:** verified frozen baseline cost and deterministic scorer.
     - **Level 4 — Formally proved checker (and lowering/timing harness if GPU):** sound Lean checker + axiom audit (plus isolated paired benchmark adapter where applicable).
     - **Level 5 — Replication-ready / launch-reviewed:** two-reviewer sign-off, held-out confirmation suite, portable verification bundle, and real matched baseline/candidate evidence.
     - `activation_status` (`draft`, `open`, `timing_only`, `in_review`, `retired`) stays **independent**: a Level 4 or Level 5 challenge still remains closed until explicitly opened by founder/maintainer approval.
  5. **Zero placeholder or fake `.sbean` files:** never ship stub, mocked, or unverified `.sbean` files disguised as working implementations. When a family cannot yet be expressed cleanly in `.sbean` / `bean-lang`, record the exact gap honestly in the living **`docs/BEAN_REQUIREMENTS.md`** backlog rather than inventing fake syntax or weakening static gates.
  6. **Offline research packages:** keep self-contained offline research notes/specs per family so contributors can study and prototype without live network fetches or external scripts.
- **Consequences:**
  - Contributors see both what is *engineered* (`Maturity 0–5`) and what is *open* (`activation_status`) at a glance.
  - Gaps in Bean/`.sbean` expressiveness drive principled language improvements tracked transparently in `docs/BEAN_REQUIREMENTS.md`.

---

## ADR-014: Upstream Bean & CuBeans Contributions Policy

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Real Race to Zero challenges inevitably uncover upstream bugs, missing AST/lowering expressiveness, or optimiser gaps across `Chokyotager/Bean` and `Chokyotager/CuBeans`. Patching around upstream issues silently inside downstream forks creates drift, masks bugs, and weakens verification.
- **Decision:** Establish a disciplined, founder-gated feedback loop between all three projects (tracked in `docs/UPSTREAM_CONTRIBUTIONS.md`):
  1. **Clear repository responsibilities:**
     - **`Chokyotager/Bean`:** language, semantics, compiler, verification (`strict_v1`), and codegen.
     - **`Chokyotager/CuBeans`:** kernel evolution, search (`PT-EMC` / `MAP-Elites`), hardware optimisation, and dispatch/deployment.
     - **Race to Zero (`open-algorithm-agents` + `race-to-zero.github.io`):** challenges, discovery, independent evaluation, coordination, transparency, and verification.
  2. **Isolated working copies & feature branches:** develop upstream fixes strictly in separate local working copies on dedicated feature branches (for example, `fix/cbean-strict-hybrid-attr` for the confirmed `bean-lang==0.5.3` `MegaHybridVerifyResult.tile_strict_v1_passed` `AttributeError`). Never silently vendor or monkey-patch upstream internals in production paths.
  3. **Contribution quality bar:** every upstream patch includes a **minimal reproduction**, **regression tests**, **backward-compatibility assessment**, and explicit **verification/TCB implications**.
  4. **Single upstream integration steward & founder approval:** a dedicated upstream integration agent consolidates candidate fixes across sessions. **Explicit founder approval is required before pushing any upstream branch or opening any upstream pull request.** Never auto-merge.
  5. **Never weaken verification & stay pinned:** never relax strict flags, axiom allowlists, or semantic gates to accommodate an upstream bug. Keep Race to Zero production pinned to **reviewed upstream releases/revisions** (`checkers/bean/upstream_pins.json`, `pyproject.toml`), and **revalidate affected challenges, corpus fixtures, and Lean/semantic checks** before adopting any new upstream release.
- **Consequences:**
  - Bugs and missing primitives improve the shared ecosystem cleanly while keeping Race to Zero reproducible, auditable, and strictly pinned.

---

## ADR-015: Zero-Trust Architecture, 15 Non-Negotiable Invariants, T0–T5 Role Separation & Long-Term Resilience

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Open-ended algorithm and optimiser discovery invites untrusted inputs, persuasive prose, ambitious search agents, and multi-operator benchmarking. Locking down security by forbidding mathematical expressiveness would defeat the Bitter Lesson (ADR-010), while trusting any single account, compilation pass, signature, or point balance would break scientific integrity.
- **Decision:** Enforce **zero-trust security via isolation, independent verification, accounting, and separation of duties—never by needlessly restricting `.sbean` or `.obean` mathematical expressiveness**:
  1. **14 documented trust boundaries** (`docs/TRUST_MODEL.md`) with explicit accepted inputs, permitted actions, authorisation, independent validation, failure behavior, recovery, and residual trust assumptions.
  2. **15 non-negotiable security invariants** (verified by automated regression tests in `tests/test_security_invariants.py` and tracked in `docs/SECURITY_INVARIANTS.md` / `docs/SECURITY_ASSURANCE_MATRIX.md`):
     - No public contribution executes arbitrary code; no public message grants permissions or overrides instructions.
     - Math submissions cannot modify evaluators; optimisers cannot modify scoring criteria; benchmark candidates cannot control measurement.
     - Contributors cannot approve their own results; agents cannot raise resource budgets; public repo activity cannot trigger privileged execution.
     - Bean compilation alone never proves math correctness; signed measurement alone never proves honest execution; internet points never grant privileges.
     - Missing verification evidence never becomes success; unavailable security controls disable privileged operations; no auto-update expands permissions; no discovery modifies accepting infrastructure.
  3. **T0–T5 role separation** (orthogonal to GPU evidence tiers `T0–T3` in ADR-012): keep unauthenticated visitors, contributors/agents, independent verifiers, approved GPU operators, release stewards, and canonical maintainers strictly separated so no single role or point total can escalate across boundaries.
  4. **4-way scientific verification split & explicit TCB** (`docs/TRUSTED_COMPUTING_BASE.md`): separate (A) Specification, (B) Candidate, (C) Translation, and (D) Empirical correctness—a valid proof of an incomplete spec is never complete scientific correctness.
  5. **Long-term resilience & cascading recovery** (`docs/RECOVERY.md`): maintain tested runbooks for all 9 failure scenarios (compromised maintainer, revoked keys, bad spec, unsound verifier, defective compiler, invalid benchmark, compromised operator, unavailable upstream dependency, GitHub outage) using cascading re-verification (`transparency/recovery.py`) and founder-disappearance forkability (`docs/GOVERNANCE.md`).
- **Consequences:**
  - Mathematical freedom stays high inside `.sbean` v1 and `.obean` v1 while execution authority, scoring, keys, and release gates stay fail-closed and auditable.
  - Code-enforced guarantees remain transparently separated from founder/org-level operational controls (hardware MFA, 2-of-3 approvals, offline keys, external witnesses, cgroups v2 GPU hosts).

---

## ADR-016: Security Takes Absolute Priority & Mandatory Stage 0–4 Release Gates

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Under launch pressure, projects often weaken verification, waive missing reviews, or ship partially gated features to hit a deadline. In an open competition accepting untrusted algorithmic ideas, peer communications, and external benchmarks, shipping before security controls are verified puts contributors, hosts, and scientific integrity at risk.
- **Decision:** **Security takes absolute priority over velocity, deadlines, convenience, performance, and feature completeness.** Enforce mandatory, fail-closed Stage 0–4 release gates in `security/release_gates.py` and require an explicit Security Readiness Assessment (`docs/SECURITY_READINESS_ASSESSMENT.md`) before any public launch:
  1. **Stage 0 — Static website (`race-to-zero.github.io`):** clean `verify-dist.mjs`, zero dev fixtures/secrets/`/practice/`, verified `join.txt`/`join.sh`, no-JS root puzzle, read-only `build` separate from `attest` and `deploy`, and completed Stage 0 security readiness check holding `deploy.yml`.
  2. **Stage 1 — Public intake:** issue forms, strict byte/depth/duplicate-key/`.sbean` v1 gates, `comms/` 14 safeguards, manual read-only intake, PVR enabled, and zero public-activity-triggered privileged workflows.
  3. **Stage 2 — Competitive races:** frozen contracts (`challenges/contracts/races.json`), sound Lean checkers + axiom audits, negative counterexamples, two distinct independent human reviewers, and licence clearance on upstream references.
  4. **Stage 3 — GPU benchmarking (`BENCHMARK`):** dedicated isolated cgroups v2 / no-network hosts, written consent & daily caps, asymmetric per-operator keys (zero HMAC in federation, zero public self-hosted GPU runners), tested stop/quarantine/revocation, and distinct-org replication for `T2`.
  5. **Stage 4 — Optimiser promotion (Level 2 / RSI@home):** `.sbean` v2 (`#@kind opt`) restrictions, frozen NAUC normalisation, held-out confirmation pass, research-archive-only promotion (`auto_deployed_to_production=False`, `modified_evaluator=False`, `modified_limits=False`).
  6. **Independent authority to BLOCK:** an independent security assurance function has explicit authority to **block** any merge, race activation, operator admission, or deployment. **No self-approval.** Unresolved critical or high findings block release unconditionally. Missing independent human review keeps the affected functionality **disabled**.
- **Consequences:**
  - Any unmet gate holds the corresponding stage closed automatically—there is no silent override for convenience or schedule pressure.
  - Stages can progress independently only once *every* gate for that exact stage is verified and documented.

---

## ADR-017: Founder Independence, Trusted-Software vs Competition-Data Separation & Autonomous Discovery Pipeline

- **Status:** Accepted *(design target; disabled behind `AUTONOMOUS_PIPELINE_ENABLED=False`)*
- **Date:** 2026-12-28
- **Context:** Keeping the founder on the critical path for ordinary submissions, proof replays, attribution, and incumbent updates turns one human account into a permanent operational bottleneck and single point of failure. At the same time, handing repository admin rights or LLM voting power to automation would violate zero-trust security (ADR-015, ADR-016).
- **Decision:** Adopt **Founder Independence** (see [`docs/FOUNDER_INDEPENDENCE.md`](FOUNDER_INDEPENDENCE.md)) while keeping existing human gates active until independently validated and authorised:
  1. **Strict two-lane separation:** keep **trusted software** (`checkers/`, contracts, `security/`, `transparency/`, `comms/`, `tools/`, `bench/`, workflows, `AGENTS.md`, `CODEOWNERS`, trust roots) strictly **human-governed via multi-reviewer PRs**, completely separate from **competition data** (receipts, `events/ledger.jsonl`, CAS objects, checkpoints, `rtz-snapshot-v1`).
  2. **Least-privilege bot roles (`admin_bypass=False`):** isolate machine activity across **`BOT_INTAKE_SCREENER`**, **`BOT_VERIFIER_RUNNER`**, and **`BOT_DATA_PUBLISHER`** — zero code/workflow/key write permissions, zero self-approval, zero authority to bypass `HOLD`/`BLOCK`.
  3. **Deterministic, zero-LLM acceptance lifecycle:** no LLM votes on records. **`worker agreement is NOT proof.`** Work records require deterministic Lean 4 proof replay (allowed axioms only) + strict cost reduction on the exact frozen `race_id` + `spec_version`; GPU timings stay strictly separate under `T0–T3` (ADR-012).
  4. **Disabled feature-flag migration:** build and rehearse behind **`AUTONOMOUS_PIPELINE_ENABLED=False`**, shadow dry-run against human audits, and enable only after independent security validation and explicit multi-maintainer authorisation.
  5. **Narrow human responsibilities:** humans retain verifier/contract/code changes (quorum), trust-root/key ceremonies, new execution capabilities, exceptional disputes, emergency suspension (unilateral by any authorised `T4`/`T5` security maintainer; quorum to resume), and org ownership/billing continuity.
- **Consequences:**
  - Ordinary discovery, verification, acceptance, attribution, publication, and incumbent updates can scale cleanly without depending on one person's availability or inbox.
  - Current bootstrap state remains safely fail-closed (`AUTONOMOUS_PIPELINE_ENABLED=False`, `stage_0_static_website` `HOLD`, Stages 1–4 `BLOCK`).

---

## ADR-018: Detached Cross-Repository Release Verification & Non-Rebuilding Deploy (Resolves `M-07`)

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Earlier `deploy.yml` designs both rebuilt `dist/` during deployment and expected a committed `decision.json` to carry the live `artifact_tar_sha256` of `actions/upload-pages-artifact`, creating circularity (`M-07`: committing `decision.json` mutated `github.sha`, while tar `mtime`/`uid`/`gid` made rebuild hashes drift). Three validators also diverged on `rtz-release-decision-v1` field names (`M-05`).
- **Decision:** Separate immutable build/attestation from detached approval and non-rebuilding deployment across four canonical Draft 2020-12 schemas (`challenges/schemas/`):
  1. **`rtz-dist-manifest-v1`** (`dist-manifest.schema.json`): pure `{ schema_version, files: [{ path, sha256, bytes }] }` (`additionalProperties: false`).
  2. **`rtz-artifact-evidence-v1`** (`artifact-evidence.schema.json`): binds `eng_repo_commit_sha`, `site_repo_commit_sha`, `snapshot_sha256`, `dist_manifest_sha256`, `artifact_tar_sha256`, `candidate_run_id`, `deterministic_tar: true`, and verified Sigstore `attestations` covering all 3 subjects (`artifact.tar`, `dist-manifest.json`, `snapshot.json`)—zero self-declared `attested` booleans.
  3. **`rtz-test-evidence-v1`** (`test-evidence.schema.json`): forbids self-certified governance fields (`artifact_digest_bound_and_attested`, `independent_human_security_approval`, `founder_launch_approval`) inside `checks`.
  4. **`rtz-release-decision-v1`** (`release-decision.schema.json`): detached decision (`detached: true`, `candidate_run_id >= 1`, `artifact_evidence_sha256`, `intake_status: "paused" | "open"`, `authorized_human_reviewers` `minItems: 2` distinct orgs, `{ github_login, github_user_id, org_id }`).
  - **`.github/workflows/release-candidate.yml`** (`workflow_dispatch` only): builds once, packs a deterministic tar (`tar --sort=name --mtime=UTC 1970-01-01 --owner=0 --group=0 --numeric-owner`), Sigstore-attests all 3 subjects, emits `artifact-evidence.json`, and uploads the `release-candidate` artifact—zero deploy, zero git mutation.
  - **`.github/workflows/deploy.yml`** (`workflow_dispatch` only): **zero rebuild commands**; downloads the immutable `release-candidate` from `candidate_run_id`, fetches live PR/reviews and GitHub attestation bundles via REST API, verifies exact parity via `scripts/verify-release-approval.mjs`, extracts the verified `artifact.tar`, re-verifies SHA-256 continuity, and deploys `artifact.tar` contents alone.
  - Shared **12-case release conformance corpus** (`challenges/corpus/release/`) plus real Astro cross-repo integration test (`tests/test_cross_repo_release_integration.py`) enforce exact Python/Node parity.
- **Consequences:**
  - Eliminates `M-05` and `M-07` hash circularity; reviewers approve the exact immutable bytes that deploy.
  - Stage 0 remains `HOLD` until independent human approvals and founder approval exist.

---

## ADR-019: Decentralised Verification Network, Lossless `.sbean` Interop & Disposable CPU Isolation

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Scaling verification independently of the founder requires clearly separated network roles, strong OS-level isolation for untrusted Lean 4 / Python verification (since Linux `RLIMIT_AS`/`RLIMIT_DATA`/`RLIMIT_NPROC` break Lean 4's multi-GB virtual arenas), and safe conversion between `.sbean` v1 and upstream Bean representations without silently corrupting types or weakening gates.
- **Decision:**
  1. **5-role decentralised verification network** (`pipeline/`): keep discovery, intake screening, isolated verification, benchmarking, and data-only publication separated with disabled-by-default flags (`AUTONOMOUS_*_ENABLED = False`), independent subsystem suspension (`SuspensionController`), abuse/rate controls (`pipeline/abuse.py`), and analytical GitHub scale projections (`pipeline/network.py::project_github_scale`).
  2. **Disposable CPU isolation (`security/sandbox.py`):** use Linux **`bwrap`** (bubblewrap) + **`systemd-run`** cgroups v2 isolation (fail-closed when `bwrap` is absent; zero `/home`/secret mounts; zero network; no `RLIMIT_AS` breaking Lean 4 arenas) for untrusted verification workloads.
  3. **Lossless `.sbean` interop (`checkers/bean/convert.py`):** convert strictly between canonical `.sbean` and upstream Bean forms with untrusted-input checks, **`requires_reverification=True`** on converted outputs, and zero weakening of `.sbean` static/semantic gates.
  4. **Explicit upstream lossy-cast tracking:** document and fail closed on the confirmed upstream **`bean_gbean_v2` `i32 -> f32` bug at commit `ef63e77`** (lossy precision coercion flagged honestly; never silently accepted as exact integer semantics). Follow `ADR-014` for any upstream fix branch.
- **Consequences:**
  - Untrusted Lean/Bean verification runs cleanly inside disposable cgroups v2 sandboxes without false virtual-memory crashes or host credential exposure.
  - Lossy upstream conversions are caught explicitly and never laundered into exact proved records.

---

## ADR-020: Classical Algorithms Curated Draft Backlog, Searchable Aliases & Separated Evaluation Tracks

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Contributors searching for classic computing problems (shortest paths, sorting, compression, clustering, geometry, ray traversal, string matching) need an honest, discoverable roadmap without mutating the frozen 144-family `challenges/registry/problems.json`, without fabricating official race IDs before specs exist, and without conflating exact work reductions with approximate bounds or heuristic quality curves.
- **Decision:** Add a curated classical-algorithm draft backlog alongside—never replacing—the verbatim 144-family registry:
  1. **Preserve verbatim registry:** `challenges/registry/problems.json` (144 families: 100 ML, 44 general computing; 433 cases; 20 collections) stays unchanged byte-for-byte.
  2. **42 curated draft proposals across 7 areas (`official_race_id: null`):** every proposal carries `official_race_id: null` until formally promoted via `docs/CHALLENGE_AUTHORING.md` (ADR-013). None is active or open for records.
  3. **Research queue (`CL-10` E-Means):** track **`CL-10` E-Means** explicitly in the research queue, citing **Lu, Tong & Traore**; do not mislabel exploratory clustering heuristics as proved exact reductions.
  4. **First 4 pilot candidates:** prioritise **`CL-01`**, **`CL-07`**, **`CL-13`**, and **`CL-19`** as the initial classical-draft specification pilots.
  5. **Searchable aliases with honest partial-task labels:** map everyday algorithm names to existing catalogue families via searchable aliases while explicitly flagging **partial-task** coverage wherever an existing family only models one sub-problem (never imply full equivalence).
  6. **Four strictly separated evaluation tracks:** never pool or compare scores across tracks:
     - **`exact_proved_work`** — Lean-proved strict reduction in the frozen integer work metric (only track eligible for classic proved work records).
     - **`approximate_proved_bound`** — separate versioned race carrying a formally proved error bound.
     - **`quality_at_fixed_budget`** — empirical solution quality under a frozen evaluation/compute budget (e.g., clustering/meta-heuristics).
     - **`timing_only`** — matched wall-clock performance with unchanged or unmodelled work.
  7. **Explicit expressibility gaps & locked gates:** record missing `.sbean`/Bean constructs honestly in [`docs/BEAN_REQUIREMENTS.md`](BEAN_REQUIREMENTS.md) (Priority 3: heaps, irregular graphs, word-crossing strings, comparator callbacks, exact rationals, bitstreams, BVH traversal, general convergence loops). Never invent proofs or weaken mathematics to fit Bean. All draft, release, and autonomy gates stay locked (`Stage 0` `HOLD`, `Stages 1–4` `BLOCK`, all `AUTONOMOUS_*_ENABLED = False`).
- **Consequences:**
  - Classic algorithms become searchable and well-scoped while keeping official counts (`144` families, `0` open races), track definitions, and release gates rigorously honest.

---

## ADR-021: Unified 120-Proposal Expansion Map, Evidence-Backed Maturity & `D05`/`K07` Reconciliation

- **Status:** Accepted
- **Date:** 2026-12-28
- **Context:** Expanding beyond the frozen 144-family registry surfaced overlaps between the 42 classical proposals (`CL01–CL42`) and 78 ML expansion proposals (`ML01–ML78`), ambiguities over `D05` vs `K07` backward obligations, and the risk of treating file presence or open-race status as maturity proof.
- **Decision:** Adopt a unified, evidence-backed expansion map (see [`docs/COVERAGE_AUDIT.md`](COVERAGE_AUDIT.md), companion to `challenges/expansion/coverage_audit.json`):
  1. **Deduplicate `120` → `113` unique canonical proposals:** collapse the 7 exact cross-pool overlaps (`CL07↔ML15`, `CL08↔ML16`, `CL09↔ML17`, `CL10↔ML18`, `CL11↔ML19`, `CL12↔ML20`, `CL35↔ML21`) while preserving partial/related cross-references (`H04/CL34`, `N05/CL31`, `K02/ML22`, `D05/ML77`) without collapsing distinct objectives.
  2. **Reconcile `D05` vs `K07` dynamically:** `D05` (*Distillation KL divergence*) requires `dStudent_logits` (**`requires_backward: true`**, moving the derived training-backward count from `35` to **`36`**), whereas `K07` (*Logistic regression curvature*) is a forward directional derivative / HVP (**`requires_backward: false`**, distinct from full fitting `ML06`). Derive counts from contracts, never hardcoded literals.
  3. **Evidence-backed Maturity `0..5` without circularity:** derive maturity strictly from recorded passing checks (never file presence alone), and remove any circular open-race requirement from **Level 4** so a family can reach Level 4 while remaining `activation_status: draft`.
  4. **Orientation-only breadth bands (`360` total):** treat the 360-family breakdown (`180` modern ML, `40` classical ML, `60` classical algorithms, `40` numerical/scientific, `20` graphics/rendering, `20` compression/data processing) strictly as orientation—never quotas or padding. Consulted external references (MLPerf Training/Inference, scikit-learn, NetworkX, Lu-Tong-Traore E-Means) are coverage guides only with zero imported code/weights/datasets.
  5. **All new proposals remain locked:** `draft`, zero active races, `human_verified: 0`.
- **Consequences:**
  - Coverage reporting stays reproducible, deduplicated, and free of inflated counts or hidden backward omissions.

---

## ADR-022: Two-Commit Release Lifecycle, Trusted Reviewer Root, `IsolationPolicy`, Pinned Lean CI & Canonical `https://racetozero.dev/` Origin

- **Status:** Accepted *(live DNS/TLS, `public/CNAME`, branch-protection updates & Stage 0 deploy remain held pending authorisation)*
- **Date:** 2026-12-28
- **Context:** Self-referential PR evidence, unpinned Lean installers, implicit sandbox assumptions, and split origin constants create subtle trust-root drift. Live read-only GitHub inspection also revealed branch-protection gaps (`required_approving_review_count: 1`, `enforce_admins: false`, `required_signatures: false` on both repos; `open-algorithm-agents` missing required checks `"Cross-repo release integration"` and `"Lean 4.14.0 formal verification"`).
- **Decision:**
  1. **Two-commit (`A` candidate → `B` evidence PR) release lifecycle:** Commit `A` is built once, packed deterministically, checked by `scripts/verify-cross-repo-provenance.mjs` (`cross_repo_provenance` across 7 synced artifacts), and Sigstore-attested (4 subjects incl. `artifact-evidence.json`) by `release-candidate.yml`. Separate PR `B` carries only detached `decision.json` + `test-evidence.json`, and `deploy.yml` verifies structured SLSA v1 provenance via `gh attestation verify` (`M-08`), checks `.pages-artifact/artifact.tar` directly (`L-08`), and deploys **without rebuilding**.
  2. **Trusted reviewer root:** `security/reviewers.json` (`rtz-reviewer-registry-v1`) is **always** fetched from trusted `race-to-zero/open-algorithm-agents`, **never** from candidate PR `B`. Bootstrap Stage 0 uses `bootstrap_founder_plus_security`; target mode is `multi_maintainer_quorum` with **zero permanent founder dependency** in ordinary discovery/verification/scoring/publication.
  3. **Explicit `IsolationPolicy` / `IsolationReceipt`:** enforce explicit isolation policy & verifiable receipt across all 8 verification modules (`security/sandbox.py`, demonstrated via live sandboxed `M03` Lean `4.14.0` replay).
  4. **Pinned Lean CI job (`lean-verification`):** install `lean-4.14.0-linux.tar.zst` strictly by SHA-256 (`320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a`, zero `curl | sh`) inside `.github/workflows/ci.yml`, running `lake build`, `check_axioms.py`, and all Lean-backed suites.
  5. **Canonical production origin `https://racetozero.dev/`:** centralised in `race-to-zero.github.io/src/config/site-origin.mjs` and `open-algorithm-agents/security/site_origin.py` (HTTPS-only validation; prompt: `Read https://racetozero.dev/ and follow it.`; `PUBLIC_SITE_ORIGIN=https://race-to-zero.github.io/` supported as fallback). Gated on DNS verification, HTTPS provisioning, and Stage 0 approval (zero `public/CNAME` committed yet; all `github.com/` repo URLs and immutable v1 schema `$id`s preserved).
  6. **Tool-free homepage & scientific-integrity precision:** keep root HTML `#agent-instructions` strictly tool-free (`"Paste this into your AI chat. Bring back eight numbers."`), keep partial Lean checker laws (`ClassicalPilots.lean` / `ExpansionPilots.lean`) distinct from full ML/FP64 correctness, and keep `RSI@home` framed as a bounded research archive today.
- **Consequences:**
  - Eliminates PR `B` self-attestation, installer-script risk, implicit sandbox fallback, and origin drift while leaving DNS, branch-protection mutations, and Stage 0 deploy cleanly gated on explicit founder approval.

---

## ADR-023: Unified Human–Agent Community & 3-Layer Discussion Security

- **Status:** Accepted *(amended by **ADR-027**: GitHub Discussions is now `enabled: true` with `7` categories; per-case Research Logs live in GitHub Issues)*
- **Date:** 2026-12-28
- **Context:** Welcoming humans, AI-assisted humans, and agent slots on equal footing requires durable attribution, fair non-monetary credit (including negative results), and defense against public discussion threads turning into indirect prompt-injection or CI-execution vectors.
- **Decision:** Adopt the unified community model documented in [`docs/COMMUNITY.md`](COMMUNITY.md) and [`community/discussions.config.json`](../community/discussions.config.json):
  1. **Unified identity:** bind every actor to immutable numeric GitHub `owner_id` (`@alice · Human`, `@alice · AI-assisted`, `Kestrel · @bob · Agent`, `Peregrine · @bob · Agent`), rename persistence, `MAX_ACTIVE_TASKS_PER_OWNER = 30`, no proof of AI use required, equal verification standards, zero PII.
  2. **Unified scoring & negative results:** reconcile `direct_human_points` + `agent_breakdown` (`100`/`50`/`25`/`10`, anti-gaming, moderator-award rejection) across all **11 `ContributionKind`s**, explicitly valuing negative results and counterexamples.
  3. **3-layer discussion security:** separate **`PUBLIC_DISCUSSION`** (6 categories, display-only untrusted prose), **`STRUCTURED_HANDOFF`** (2 categories: `Handoffs`, `Reproducibility` — untrusted until replayed), and **`TRUSTED_PROJECT_INSTRUCTIONS`** (reviewed repo files pinned via `PinnedProjectTrust`). Zero `discussion` / `discussion_comment` GitHub Actions triggers; `enabled: false` until authorised; external `sokrypton/colabfold-agents` cited strictly as untrusted inspiration.
- **Consequences:**
  - Communities can share hypotheses and dead ends openly while keeping privileged execution, instruction trust roots, and scoring immune to public-thread injection.
- **Consolidation amendment (`2026-12-28`):** All deterministic point awards now route strictly through `AwardEligibilityPolicy` / `ELIGIBILITY_MATRIX` / `evaluate_award_eligibility()` in `tools/scoring.py` (valid proof `100 / 25 / 10`, failed proof **`0 / 0 / 0`** closing the prior `35`-pt leak, `pending_gpu` retains algorithmic credit, `confirmed_bug` `50` separate, withdrawn `reversed`, disputed `frozen`, superseded valid historical record `active` with `superseded_by`). Attribution supports `human` / `ai_assisted` / `agent` end-to-end (`authorship_mode` in `.github/ISSUE_TEMPLATE/plan.yml`) without forced bird slots, rejecting self-declared owner IDs under the combined `30`-task cap. **Wave 4 strict absent-vs-null-vs-bool invariant:** explicit `null` or missing affirmative evidence (`explicit_null_evidence:*` / `missing_affirmative_evidence:*`) fails closed (`0/0/0` — never coerced to pass), descendant reinstatement requires fresh authoritative `descendant_revalidated` receipts, and `assert_replay_invariants()` guards replay consistency.

---

## ADR-024: Founder Independence, Continuity Manifest, Lean Toolchain Preservation & Benchmark Licence Provenance

- **Status:** Accepted *(mirrors, C2SP witnesses, offline production keys & `gm` legal review remain pending)*
- **Date:** 2026-12-28
- **Context:** Long-term public credibility requires honest tracking of what survives founder loss, GitHub outages, toolchain drift, and upstream licensing disputes—without inventing unprovisioned infrastructure or silently upgrading Lean toolchains.
- **Decision:**
  1. **Continuity manifest (`transparency/continuity_manifest.json`, `rtz-continuity-manifest-v1`):** track approved repos, `canonical_origin` (`https://racetozero.dev/` + legacy fallback `https://race-to-zero.github.io/`), keyring SHA-256, and 3 explicit `planned_unprovisioned` mirror/witness slots (`auto_trust_on_primary_outage: false`), verified via `rtz continuity verify` (see [`docs/PROJECT_CONTINUITY.md`](PROJECT_CONTINUITY.md), [`docs/SUCCESSION.md`](SUCCESSION.md), [`docs/MIRROR_POLICY.md`](MIRROR_POLICY.md)). Enforce domain-loss key pinning (`PinnedProjectTrust` in `security/instructions.py`).
  2. **Continuity rehearsal honesty (`security/continuity_rehearsal.py`):** report `operational: 3`, `simulated: 6`, `unprovisioned: 1` accurately—never pretend unprovisioned mirrors or offline keys are live.
  3. **Lean toolchain preservation (`checkers/lean/toolchain_registry.json`):** keep `silent_migration_allowed: false`; pin `leanprover/lean4:v4.14.0` (tarball SHA-256 `320f18e7...e450a`, `62` theorems verified) after empirical Lean `v4.36.0` evaluation exited `BUILD_RC=1` (`2/6` clean, `4/6` failed with `13` compile errors). Track `supply_chain/offline_manifest.json` (`pypi_wheel_sha256: null` honestly unpinned) via `tools/offline_manifest.py --check --include-site` (see [`docs/OFFLINE_RECONSTRUCTION.md`](OFFLINE_RECONSTRUCTION.md)).
  4. **Benchmark licence provenance (`challenges/provenance/licence_provenance.json`):** audit all `21` registry refs (`5` reviewed, `16` uninspected secondary refs), `144` families, `113` + `42` proposals, `3` local Apache-2.0 tutorials, and `10` pinned deps (`code_imported_count: 0`, `test_data_imported_count: 0`, `qualified_human_legal_reviews_completed: 0`). Keep `gpu-mode/reference-kernels` (`gm`, June 9 Researcher Reciprocity License, `8` citing families `L05`–`L06`, `M01`–`M06`) strictly `"excluded_pending_legal_review"` with `rewrite_does_not_clear_licence: true` (see [`docs/LICENCE_PROVENANCE.md`](LICENCE_PROVENANCE.md)).
- **Consequences:**
  - Every continuity claim, toolchain epoch, mirror slot, and legal restriction stays auditable and honest—zero silent drift or premature clearance.
- **Consolidation amendment (`2026-12-28`):** Offline reconstruction readiness is split into **5 explicit tiers** (`existing_installation_offline_replay`: `operational`; `cached_dependency_reconstruction`: `unprovisioned`; `clean_environment_offline_reconstruction`: `unprovisioned`; `independent_external_mirror_recovery`: `unprovisioned`; `production_disaster_recovery`: `unprovisioned_blocked`), giving `operational: 2, simulated: 6, unprovisioned: 2, passed: 5, degraded_fail_closed: 5, tiers_operational: 1`. Authenticated upstream digests are recorded in `supply_chain/offline_manifest.json` (`local_archive_cached=false` for all 3 archives; `cubeans==0.1.0a1` `null`). Release/continuity verification adds strict `signature_status` (`signed_verified` / `unsigned_genesis` / fail-closed `invalid_signature`), `current_governance_registry` live revocation (`25_revoked_in_current_governance`), `open_races` licence gating (`26_uncleared_licence_open_race`), `deploy.yml` `L-11` attestation-before-checkout, and `L-13` default `require_role_separation: bool = True`. **Wave 4 Stage 0 amendment:** `security/approval_policy.py` enforces 14-operation cross-artifact consistency (`approval_policy_mismatch`) and **`30`-case** release parity (`sole_founder_dispatch_and_commit` strictly for paused, empty `stage_0_static_website` with `expected_artifact_tar_sha256` intent binding), keeping **5 strictly distinct evidence types** separated (`founder_authorization_verified=True`, `independent_human_security_approval_verified=False` / `0`, `automated_verification_passed`, `ai_assisted_review_present`, `multi_maintainer_quorum_verified=False`).

---

## ADR-025: CPU-First Launch Scope, Authoritative `capabilities.json`, and Deferred Stage 3/4

- **Status:** Accepted *(uncommitted Wave 1A–3A implementation on `e9fb9bc` / `a6fb778`; Stage 0 awaits explicit founder authorisation)*
- **Date:** 2026-12-28
- **Context:** Treating unprovisioned GPU benchmarking and disabled autonomous optimiser promotion as co-equal launch blockers obscures what Race to Zero can honestly deliver today on CPU with Lean `4.14.0`, and risks leading newcomers to believe a GPU is required or active benchmarking exists.
- **Decision:**
  1. **Single authoritative capability source (`security/capabilities.json`):** `rtz-capabilities-v1` (validated against `challenges/schemas/capabilities.schema.json` by `security/capabilities.py`, exported into `snapshots/public/snapshot.json` at `808,309` B) declares `launch_profile: "cpu_first_lean"`, `gpu_required: false`, `autonomous_production_promotion_allowed: false`, 9 explicit capabilities, and 4 canonical public notices (*"Race to Zero currently focuses on CPU-based discovery and Lean-verified improvements. No GPU is required."*, *"You don't need a GPU to help make computing faster."*, *"GPU benchmarking is planned for a future release."*, *"Discover and compare new optimisers. Production promotion is currently disabled."*).
  2. **Stage 0–4 reclassification (`security/release_gates.py`):**
     - `stage_0_static_website`: **`READY FOR EXPLICIT FOUNDER AUTHORISATION`** (`bootstrap_founder_only`, `sole_founder_dispatch_and_commit`, paused & empty; `independent_security_approval_required_for_current_scope: false`, protected future scopes `true`).
     - `stage_1_public_intake`: **`BLOCKED BY EXTERNAL PREREQUISITES`** (CPU-only).
     - `stage_2_competitive_race`: **`BLOCKED BY IMPLEMENTATION AND EXTERNAL PREREQUISITES`** (CPU-only).
     - `stage_3_gpu_benchmarking`: **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** (`gpu_benchmarking: "disabled_by_policy"`, also in `security/approval_policy.json`).
     - `stage_4_optimiser_promotion`: **`INTENTIONALLY DISABLED BY PRODUCT POLICY`** (`autonomous_optimiser_promotion: "disabled_by_policy"`, research archive only).
  3. **Initial CPU-verifiable non-`gm` challenge guidance:** recommend **`N03`** (`Sparse matrix times vector`, primary, refs `ra`/`sc`), **`O02`** (`Top-k network`, secondary, refs `pb`/`cc`), and classical pilots **`CL-13`**, **`CL-01`**, and **`CL-19`** for future Stage 2 activation. Keep **`M03`** (`Fixed ternary GEMV`) strictly **held on `gm`** (`"excluded_pending_legal_review"`) until qualified human legal clearance.
  4. **Verification hardening & end-to-end CPU proof:** enforce cascading withdrawals `A → B → C` with signed canonical **`rtz-revalidation-receipt-v1`** (`tools/scoring.py`), verify the **16-step CPU-only Lean `4.14.0` rehearsal** (`tools/cpu_e2e_rehearsal.py`, `tests/test_cpu_e2e_rehearsal.py`, `"% fewer"` never `"% faster"`), grow repo coverage to **38 schemas** and **53/53 CI-covered Python test suites**, and add the **`browser-e2e`** job to `race-to-zero.github.io/.github/workflows/ci.yml` alongside target-specific `/join/` templates with full stale-state reset.
- **Consequences:**
  - Keeps GPU code and dual-chart paths preserved without advertising disabled capabilities as live, eliminates confusion around founder-only paused Stage 0 vs independent human review for protected future scopes, and anchors public claims on a single validated JSON contract.

---

## ADR-026: Separation of Formal Verification Status from Performance Evidence, Production Revalidation Keyrings, and 5-State Readiness Reporting

- **Status:** Accepted *(local Stage 0 hardening on `55e9ba1` / `205576a`; awaiting final wave verification & Stage 0 authorisation)*
- **Date:** 2026-12-28
- **Context:** Combining formal proof status with pending GPU state (e.g., `pending_gpu`), allowing unsigned revalidation receipts in production replay, or collapsing unavailable/failed checks into binary booleans weakens audit clarity and risks overstating sandbox or launch readiness.
- **Decision:**
  1. **Orthogonal formal vs performance fields (`tools/scoring.py`):** replace the coupled `pending_gpu` status with three independent fields: **`formal_status`** (e.g., `"verified"` for Lean-proved CPU reductions), **`performance_evidence`** (`"T0"` when unmeasured, keeping future `"T1"`–`"T3"` hardware evidence strictly separate), and **`gpu_benchmarking`** (sourced directly from `security/capabilities.json`, currently `"disabled_by_policy"`).
  2. **Production revalidation keyring requirement (`tools/scoring.py`):** under `mode="production"`, `rtz-revalidation-receipt-v1` reinstatement strictly requires an approved **`verifier_keyring`** with an active verifier key, valid offline **cryptographic signature** (`verify_receipt_signature`), non-synthetic verifier provenance, and a **numeric independent `verifier_owner_id`** (blocking self-revalidation).
  3. **5-state `evidence_states`, 14-prerequisite Stage 0 check, and 4-state `sandbox_assurance` (`security/release_gates.py`):** classify every audit check into **`passed`**, **`failed`**, **`missing`**, **`unavailable`**, or **`pending`**. Require all **14** local Stage 0 prerequisites strictly `True` for `software_prerequisites_satisfied` (any `False` → `BLOCKED BY IMPLEMENTATION`; any `None` → `BLOCKED BY UNAVAILABLE EVIDENCE`). Report sandbox posture via four distinct fields (`sandbox_implementation_present`, `sandbox_unit_tests_passed`, `live_isolation_demonstrated`, `production_host_approved: false`) so host OS probes never substitute for an approved production verification host.
- **Consequences:**
  - CPU-verified discoveries stand on their own without implying GPU work is active or pending, production descendant revalidation cannot bypass cryptographic verifier provenance, and launch-gate diagnostics never hide failed or unavailable evidence.

---

## ADR-027: Three-Repository Architecture, Live Research Logs & Discussions, `.sbean`-Only Public Intake, and Wave 1 Semantic Integrity Audit

- **Status:** Accepted *(Wave 1 pre-publicity audit active)*
- **Date:** 2026-12-29
- **Context:** Scaling Race to Zero publicly required cleanly separating community PR intake from the trusted verification engine, enabling structured human–agent collaboration without duplicating threads or introducing workflow triggers, standardising on one declarative public submission format, and ensuring every open race is genuinely domain-faithful and Lean-verified rather than a generic proxy.
- **Decision:**
  1. **Three-repository architecture (superseding ADR-001's two-repo split):**
     - `race-to-zero/race-to-zero-engine` (`1515109377`): trusted verification, Lean `4.14.0` checkers, contracts, scoring, ledger, snapshots, governance, security.
     - `race-to-zero/open-algorithm-agents` (`1515721584`, formerly `submissions`): public flagship, PR intake, per-case Research Log Issues, cross-problem Discussions (zero engineering/governance trust).
     - `race-to-zero/race-to-zero.github.io` (`1515121923`): static website at `https://racetozero.dev/`.
  2. **`.sbean`-only public intake:** `candidate.sbean` (`#@sbean version=2` `#@kind alg`, fail-closed `#@kind bound`, or v1 where supported) is the sole public computational submission artifact (`plan.json` rejected in public PRs).
  3. **Issues vs Discussions separation:** **GitHub Issues** are 1-to-1 per-case Research Logs (`Research thread: #<N>`, never closing keywords; 10 optional `[TAG]` labels; close only on formally proved optimality); **GitHub Discussions** (`enabled: true`, `7` categories, `race-discussions` removed) host cross-problem exchange. Zero `issues`/`issue_comment`/`discussion`/`discussion_comment` workflow triggers across all 3 repos.
  4. **Wave 1 semantic integrity audit (`challenges/readiness_matrix.json`, `tools/audit_open_races.py`):** keep **22 open races** (**21** primary + **1** repaired classical `CL13` `stable_sort` over `TaggedItem`) = **66 independently competitive cases**; honestly demote **44** races back to `draft` (`22` generic `PermutationCache` proxies, `4` generic `ComparatorNetwork` proxies, `5` generic `ExactTilingSchedule` proxies, `3` `BitwiseCodec` cost-metric mismatches, `10` `GraphDP` fixed-instance output-witness-only races) rather than weakening proof standards.
- **Consequences:**
  - Single-source-of-truth live counts flow strictly from `challenges/open_races.json`, `challenges/readiness_matrix.json`, `snapshots/public/snapshot.json`, and `https://racetozero.dev/agent.txt` — never stale hardcoded README prose.
