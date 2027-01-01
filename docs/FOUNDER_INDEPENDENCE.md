# Founder Independence & Target Autonomous Discovery Architecture

> **The founder must never sit on the critical path for ordinary discovery, verification, acceptance, attribution, publication, or incumbent updates.**

**Current status (honest bootstrap state):** **Design & target architecture only.** Production automation remains **disabled** (`AUTONOMOUS_PIPELINE_ENABLED=False`), `stage_0_static_website` is on **`HOLD`** awaiting independent human security approval and founder approval, and Stages 1–4 remain **`BLOCK`**. Existing human Stage 0–4 release gates stay active until every replacement control is independently validated and explicitly authorised. Canonical origin: `https://racetozero.dev/` (`public/CNAME` absent pending DNS/TLS/Stage 0 approval). See [`docs/PROJECT_CONTINUITY.md`](PROJECT_CONTINUITY.md) and [`docs/SUCCESSION.md`](SUCCESSION.md) for the `operational: 3` / `simulated: 6` / `unprovisioned: 1` continuity matrix and 3-steward succession target.

---

## 1. Strict separation: trusted software vs competition data

Never let an automated competition bot modify the rules, code, or keys that judge it.

| Lane | Contents | Who can update it | Protection |
|---|---|---|---|
| **Trusted software** *(human-governed)* | `checkers/`, `challenges/contracts/`, `challenges/<ID>/v*/`, `security/`, `transparency/`, `comms/`, `tools/`, `bench/`, `.github/workflows/`, `AGENTS.md`, `CODEOWNERS`, signing trust roots | Human maintainers via **multi-reviewer PRs** (target 2-of-3 quorum; zero self-approval) | Branch protection, required CI checks, independent security review; **bots cannot write or merge here** |
| **Competition data** *(isolated machine-generated path)* | Verified intake receipts, append-only `events/ledger.jsonl` records, `RTZ-NNNNNN` CAS objects, checkpoints, leaderboard/snapshot exports (`rtz-snapshot-v1`) | Least-privilege isolated automation roles (**`BOT_INTAKE_SCREENER`**, **`BOT_VERIFIER_RUNNER`**, **`BOT_DATA_PUBLISHER`**) — **only once authorised** | Strictly scoped path/action allowlists, **`admin_bypass=False`**, zero workflow/code/key permissions, deterministic verification before publication |

### Least-privilege bot roles (`admin_bypass=False`)

| Role | Permitted scope | Explicitly forbidden |
|---|---|---|
| **`BOT_INTAKE_SCREENER`** | Fetch bounded issue payloads, run static `.sbean`/JSON/comms sanitisation, emit immutable intake receipts | Cannot execute code, prove records, modify specs, write `events/`, or push to `main` |
| **`BOT_VERIFIER_RUNNER`** | Reconstruct canonical inputs inside disposable isolated workers (cgroups v2 / no network / no creds), run deterministic Lean/semantic/resource checks, sign verification receipts | Cannot alter checker code, bypass axiom/spec checks, approve its own PRs, or publish snapshots directly |
| **`BOT_DATA_PUBLISHER`** | Verify valid deterministic receipts match frozen specs + strict cost reduction, append linked `events/` entries, rebuild `rtz-snapshot-v1` + checkpoint, open/update data-only publication commit | **`admin_bypass=False`**; zero write access to code, workflows, `CODEOWNERS`, `keyring.json`, or release gates; zero authority to override `HOLD`/`BLOCK` |

---

## 2. Deterministic, zero-LLM acceptance lifecycle

No language model votes on, interprets, or approves a competitive record.

1. **Receive & freeze:** `BOT_INTAKE_SCREENER` hashes and validates incoming bounded JSON / `.sbean` v1 input against the frozen `race_id` + `spec_version` (rejecting unsafe syntax, raw `.bean`/`.cbean`/`.lean`/`.cu`, forged identity, and stale versions).
2. **Independent deterministic verification (`P1.1` verified offline):** disposable isolated `BOT_VERIFIER_RUNNER` instances reconstruct from internal templates, enforce resource bounds, check semantics, and replay the **pinned Lean 4 kernel + axiom audit**. Demonstrated offline with **real Lean `4.14.0` M03 proof replay** (`baseline 80 -> candidate 48` accepted as `RTZ-000002`, `0` founder actions).
   - **Worker agreement is NOT proof.** Two or ten workers agreeing on an unproved claim earns zero record status.
3. **Deterministic acceptance & incumbent update:** accept a work-metric **record** *only* if:
   - All required formal/semantic/gradient/resource checks pass or prove with allowed axioms only,
   - The derived integer cost is **strictly less** than the current verified incumbent on the exact same `race_id` + `spec_version` (ties keep the earlier incumbent), and
   - No dispute/revocation freeze is active.
4. **Separate empirical GPU track:** hardware timings remain strictly separate under `T0–T3` evidence tiers (`docs/GPU_ATTESTATION_AND_TIMING.md`, `ADR-012`)—never eligible to award a work record or bypass distinct-org replication.
5. **Attribution & publication:** append the hash-linked `RTZ-NNNNNN` event (preserving parent lineage and owner ID), update RFC 6962 Merkle tree + signed checkpoint, and rebuild `rtz-snapshot-v1`. Corrections append linked reversals rather than mutating history.

> **Mandatory benchmark disclaimer:** *An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred.*

---

## 3. Safe migration path (behind disabled production flags)

All autonomous pipeline components are built and rehearsed **behind disabled production flags** (`AUTONOMOUS_PIPELINE_ENABLED=False`):

1. **Phase FI-1 (docs & contracts):** publish architecture, least-privilege role specs, and ADR-017 with zero change to live gates.
2. **Phase FI-2 (offline implementation & adversarial rehearsal):** implement isolated intake/verifier/publisher code paths behind `AUTONOMOUS_PIPELINE_ENABLED=False`, testing forged receipts, `worker agreement != proof`, `admin_bypass=False`, path-escape attempts, rollback, and duplicate/tie handling.
3. **Phase FI-3 (shadow dry-run):** run automation in read-only shadow mode alongside human reviewers, comparing machine receipts against independent human audits for zero discrepancies.
4. **Phase FI-4 (independent security validation & explicit authorisation):** obtain independent security verification plus multi-maintainer sign-off before enabling *data-only* autonomous publication one race version at a time. Existing human Stage 0–4 gates stay active until then.

---

## 4. Complete table of remaining human operator dependencies

Even at full target maturity, the **remaining founder-dependent / human-governed operations** are strictly bounded:

| Dependency | Why humans retain control | Who acts |
|---|---|---|
| **1. Bootstrap reviewer registry (`security/reviewers.json`)** | Bootstrap remains `bootstrap_founder_governed` (`@Chokyotager`, `39216971`, `race-to-zero-founder`), with `@riatzukiza` (`10676925`, `independent-riatzukiza`) appointed via governed PR #1 as first independent human `security_reviewer` (consent, MFA, independence, and zero `MERLIN` approval authority attested on `2027-01-01T02:20:11Z` at `engine#1#issuecomment-8270995991`; affiliation not separately stated; active under bootstrap_founder_governed following founder authorisation and written reviewer consent); target **`multi_maintainer_quorum`** / **`established_decentralised`** removes any permanent founder dependency. Registry is always fetched from trusted `race-to-zero/race-to-zero-engine`, never PR `B`. | Reviewed PR (`require_reviewed_pr: true`, `allow_self_appointment: false`, `min_distinct_orgs: 2`) |
| **1b. Live branch-protection hardening** *(read-only audit gap)* | Both repos currently show `required_approving_review_count: 1`, `enforce_admins: false`, `required_signatures: false`; `open-algorithm-agents` lacks required checks `"Cross-repo release integration"` & `"Lean 4.14.0 formal verification"` (not mutated without authorisation). | Org admin update once approved |
| **1c. Operation approval policy (`security/approval_policy.json` · `security/approval_policy.py`)** | Enforces cross-artifact agreement across `approval_policy.json`, `reviewers.json`, `decision.json`, and `stage` (`approval_policy_mismatch`). `14` operations: `bootstrap_founder_only` permits **initial `stage_0_static_website` launch only** (paused, `open_races=[]`, `A != B`, `expected_artifact_tar_sha256` intent binding); `6` routine operational lanes are **Automated** (disabled pending prerequisites); `7` trust-boundary rows keep **`cannot_be_automated: true`**. Graduation path: **bootstrap (`bootstrap_founder_only`) → multi-maintainer quorum (`multi_maintainer_quorum`) → founder-independent ordinary operations**. See [`docs/GOVERNANCE.md`](GOVERNANCE.md). | `rtz-approval-policy-v1` + `30`-case release parity |
| **2. Verifier, contract & code changes** | Changing math specs, Lean checkers, cost models, or pipeline code alters the ground truth of the competition | Multi-maintainer quorum (target 2-of-3; zero self-approval) |
| **3. Initial key / trust-root ceremony** | Generating, rotating, or revoking offline `hybrid-ed25519-ml-dsa-65` signing roots and appointing bot identities | Authorised offline key custodians + public keyring audit |
| **4. New execution capabilities & unlocking Stages 0–4** | Enabling a new backend, Lean/Bean toolchain version, `.obean` capability, GPU host class, or advancing any Stage 0–4 release gate | Independent human security review + founder/maintainer quorum |
| **5. Legal / licensing approval** | Reviewing non-permissive or reciprocity-licensed benchmarks (e.g., `gpu-mode/reference-kernels`, June 9 Researcher Reciprocity License) | Founder / legal review |
| **6. Exceptional disputes & emergency suspension** | Subtle spec ambiguities/collusion appeals, or halting a compromised key/bad checker/runaway bot immediately | Public reviewer thread; unilateral pause by **any authorised `T4`/`T5` security maintainer** (quorum to resume) |
| **7. Organisation ownership & billing continuity** | GitHub org custody, registrar/domain renewal, optional CDN/mirror funding | Org admin group (target ≥2 independent individuals) |

---

## 4b. Bounded recursive self-improvement (`RSI@home` · `/rsi-at-home/`)

> **Mission:** *Help computers get better at getting better.*
>
> **“The optimisers can recursively improve themselves, but cannot rewrite the rules by which improvement is established.”**

Level 2 RSI@home optimisers (`.sbean` v2 `#@kind opt`) evolve search strategies inside a human-reviewed **research archive only** (`autonomous_production_promotion_allowed: false`)—zero auto-deployment, zero mutation of evaluators, Lean verifiers, scoring rules, resource caps, or security policies. Empirical NAUC tracks (eval-count vs wall-clock) stay strictly separate from formal Level 1 Lean proof records.

---

## 5. Residual trust assumptions

1. **Software TCB:** Lean kernel soundness, pinned Bean/compiler toolchains, OpenSSL libcrypto (`>= 3.5` for PQ), Python runtime, and GitHub Actions runner integrity (see [`docs/TRUSTED_COMPUTING_BASE.md`](TRUSTED_COMPUTING_BASE.md)).
2. **Specification fidelity:** a deterministic pipeline faithfully checks the *frozen* contract—only scientific review and bug reports catch an incomplete spec.
3. **Bot credential isolation:** a compromised `BOT_DATA_PUBLISHER` token could attempt bad data pushes; `admin_bypass=False`, deterministic replay by `rtz verify`, and external checkpoint witnesses bound and expose damage immediately.
4. **Physical hardware honesty:** cryptographic signatures and TEE attestation alone do not prove physical elapsed-time integrity on GPU hosts.
5. **Bootstrap single-owner risk:** until additional independent maintainers join and `AUTONOMOUS_PIPELINE_ENABLED` is safely migrated, `@Chokyotager` remains the sole initial `CODEOWNER`.

---

## 6. Measured Wave 1 offline evidence & operating cost model

### Measured Wave 1 offline simulations (`pipeline/scale_sim.py` — synthetic offline evidence, zero live intake)

| Benchmark | Measured result | Key observed counters |
|---|---|---|
| **Primary offline acceptance test** | **`0.0258 s`**, **`0` founder actions** | `PLOVER · @alice` (`RTZ-000002`, cost `48`) → `PIPIT · @bob` (`RTZ-000003`, cost `46`); `handoffs_emitted: 3`; `notifications_emitted: 3` |
| **10,000-submission simulation** | **`1.0816 s` (~`9,245` / sec)** | `accepted_for_verification: 8850`, `verified_count: 8316`, `duplicate_rejected: 825`, `hostile_or_rate_rejected: 325`, `unproved_or_llm_rejected: 534`; ledger sharding `<= 1.5 MB/file` |
| **30-day founder-absence simulation** | **`0.0455 s`** | `discoveries_accepted: 33`, `worker_outages_recovered: 10`, `conflicting_reports_rejected: 1`, `revocations: 1`, `descendants_flagged_for_recheck: 1`, `appeals_filed: 1`, `subsystem_suspensions: 1`, `malicious_changesets_blocked: 4` |

### Analytical GitHub-native scale projections (`pipeline/network.py::project_github_scale`)

*Assumptions: `0.5` submissions/contributor/day, `2` batched API calls/sub, `12` CDN/Pages polls/contributor/day, `1` CI job/sub @ `0.5` min, `24` snapshot deploys/day @ `1.0` min, `12 KB` submission + `36 KB` receipt. Planning estimate only — never assume unlimited free hosting.*

| Active contributors | Submissions / day | API calls / day *(headroom)* | CI min / month | Git growth / month | Releases storage / month | Cost posture *(free / metered)* | Bottleneck flags |
|---:|---:|---:|---:|---:|---:|---|---|
| **100** | `50` | `172.0` *(`99.57%`)* | `1,470` | `17.58 MB` | `52.73 MB` | **`$0.00` free / `$0.00` metered** | None |
| **1,000** | `500` | `1,072.0` *(`97.32%`)* | `8,220` | `175.78 MB` | `527.34 MB` | **`$0.00` free / `$49.81` metered** | Monitor batching & review load |
| **10,000** | `5,000` | `10,072.0` *(`74.82%`)* | `75,720` | `1,757.81 MB` | `5,273.44 MB` | **`$0.00` free / `$591.35` metered** | **Git `> 500 MB/mo` & CI `> 50k min/mo`** — shard ledger epochs, add static CDN mirrors, keep CI lean |

*(For the broader 100,000-participant federated-mirror planning estimate, see [`docs/DECENTRALISED_ARCHITECTURE.md`](DECENTRALISED_ARCHITECTURE.md).)*

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
