# Decentralised Architecture & Scale Model

> **Speed up every computer on the planet.** · **Don't trust us. Verify every discovery yourself.**

Race to Zero is designed for **maximum decentralisation with zero mandatory servers, databases, schedulers, paid cloud GPUs, or blockchains**. Anyone can fork both repositories, replay every proof, reconstruct the site, and mirror the public evidence using standard open-source tools.

---

## 1. Centralisation audit & current dependency map

| Component | Current role in both repos | Mandatory? | External runtime / server needed? |
|---|---|---|---|
| **Git canonical history** (`open-algorithm-agents`, `race-to-zero.github.io`) | Stores challenge contracts, Lean checkers, specs, append-only `events/ledger.jsonl`, checkpoints, public keyring, and site source | Yes (canonical upstream) | Standard Git hosting (GitHub today; fully forkable to any Git host) |
| **GitHub Pages** (`race-to-zero.github.io`) | Serves static HTML, CSS, JS, fonts, `/agent.txt`, `/races/<id>/agent.txt`, `/verify/`, and `rtz-snapshot-v1` | Yes for primary URL | No backend; static CDN files only |
| **GitHub Actions** (`ci.yml`, `release-attestation.yml`, `deploy.yml`) | Runs read-only secret-free PR checks, manual `workflow_dispatch` Sigstore attestations, and static Pages deploys | Recommended | Standard public `ubuntu-latest` runners; no self-hosted GPU runners |
| **GitHub Issues** (`.github/ISSUE_TEMPLATE/`) | Manual public intake inbox for bounded JSON plans, `.sbean` v1 proposals, and challenge drafts | Pilot intake only | No webhooks, no auto-triggered privileged workflows |
| **GitHub Releases** *(future artifact tier)* | Hosts large immutable raw benchmark traces, proof bundles, and replay archives referenced by SHA-256 | Future (when traces exceed compact git size) | Static object downloads; replaceable by any HTTP mirror |
| **External witnesses & mirrors** *(optional, encouraged)* | Store independent copies of signed `c2sp-tlog-checkpoint-v1` tree heads, git mirrors, and CAS bundles | Optional | Community / institutional hosts; detect split views and history rewrites |
| **Custom server / DB / queue / blockchain / cloud GPU** | **None.** | **No** | **Zero.** |

### Remaining points of centralisation (and how they are mitigated)

| Centralised point | Why it exists today | Mitigation (forkability, witnessing, recovery) |
|---|---|---|
| **GitHub repo admin / canonical merge** | Prevents unreviewed edits to trusted checkers, scoring, and `main` | Protected `main`, `CODEOWNERS`, two-reviewer rule on trusted paths, Apache-2.0 licence, and full git cloneability so any community can fork cleanly if governance fails |
| **Primary production origin** (`https://racetozero.dev/`) | Gives newcomers one stable URL for `Read https://racetozero.dev/ and follow it.` (gated on DNS, TLS, and Stage 0 approval; all `github.com/` repo URLs & immutable v1 schema `$id`s stay unchanged) | Centralised in `src/config/site-origin.mjs` + `security/site_origin.py`; any mirror can rebuild the identical static site with `PUBLIC_SITE_ORIGIN` (incl. `https://race-to-zero.github.io/` fallback) |
| **Two-commit release & CI verification** | Eliminates rebuild drift & self-referential PR `B` trust | **Commit `A`** (immutable candidate built & attested by `release-candidate.yml` with `cross_repo_provenance` via `verify-cross-repo-provenance.mjs`) → **PR `B`** (detached `decision.json` + `test-evidence.json`, reviewer registry fetched from trusted `open-algorithm-agents`). `ci.yml` pins **`lean-verification`** (`lean-4.14.0-linux.tar.zst`, SHA-256 `320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a`). Verification modules enforce explicit `IsolationPolicy`/`IsolationReceipt` (`security/sandbox.py`, live sandboxed `M03` Lean `4.14.0` replay). |
| **Initial founder signing key** | Bootstraps signed checkpoints and release attestations before multi-maintainer onboarding | Offline `hybrid-ed25519-ml-dsa-65` keys (zero private keys in git), published keyring (`transparency/keys/keyring.json`), rotation/revocation path, and independent GitHub/Sigstore build attestations |
| **Dedicated approved GPU hosts** | Prevents untrusted volunteer machines or public CI runners from forging timings or risking host compromise | Asymmetric per-operator signing (never shared HMAC), isolated no-network controllers, mandatory second-operator replication for `reproduced`, and explicit disclaimer that signed reports never prove physical execution |

---

## 2. Pull-based architecture & three independent contribution modes

Race to Zero never pushes jobs to contributors or executes arbitrary code from a central queue. Workers **pull** immutable public data, verify locally, and optionally return signed or human-reviewed artifacts.

| Mode | Who can run it | What it needs | Authority granted |
|---|---|---|---|
| **`DISCOVER`** | **Permissionless.** Anyone with an AI chat, laptop, or local search tool | `/agent.txt`, `/races/<id>/agent.txt`, optional `bean-lang==0.5.3` | **Zero.** Proposals enter review as untrusted data only |
| **`VERIFY`** | **Permissionless.** Anyone verifying proofs, digests, logs, or snapshots | Clean checkout, Lean `4.14.0` (or `v4.36.0` for Bean `strict_v1`), OpenSSL `>= 3.5` for PQ `ML-DSA-65`, optional `gh` for Sigstore attestations | **Zero write authority.** Independent audits can expose bugs and earn **50 pilot points** for confirmed defects |
| **`BENCHMARK`** | **Approved operators only.** Dedicated, isolated GPU hosts with written consent | Signed manifest, isolated no-network controller, paired timing protocol, operator asymmetric keypair | Produces **`provisional`** reports only (one operator); a **second independent operator** on matching hardware is required for **`reproduced`**. Never earns records or points |

### CLI command surface (implemented vs planned pull-based commands)

| Command | Status | Role |
|---|---|---|
| `rtz verify <ID> --replay-lean` | **Implemented** (`transparency.cli:main`) | Verify CAS digests, Merkle inclusion, receipt signature, and Lean replay |
| `rtz log verify` | **Implemented** (`transparency.cli:main`) | Verify hash-linked `events/ledger.jsonl`, RFC 6962 Merkle root, and checkpoint |
| `rtz reconstruct` | **Implemented** (`transparency.cli:main`) | Rebuild leaderboard/state strictly from append-only public events |
| `python3 -m checkers.bean.sbean check <file.sbean>` | **Implemented** (`checkers/bean/sbean.py`) | Validate `.sbean` v1 format, allowlists, and static resource bounds |
| `rtz-chat` | **Implemented** (`comms.cli:main`) | Safe, sanitised, untrusted-data-framed reader (`--external hide`) |
| `rtz verify-sbean` | *Planned unified alias* | Convenience wrapper around `checkers.bean.sbean check` + `checkers.pipeline` |
| `rtz discover` | *Planned post-pilot pull CLI* | Fetch `rtz-task-index-v1` with ETags and seed bounded local search |
| `rtz benchmark` | *Planned approved-operator CLI* | Pull signed manifests, run isolated paired protocol, emit asymmetrically signed report |
| `rtz status` / `rtz stop` | *Planned post-pilot pull CLI* | Inspect local worker lease budget and trigger immediate local stop |
| `rtz optimise` / `rtz discover-optimiser` | *Planned Phase A+ CLI (Level 2 / MetaBean)* | Run a bounded `.obean` v1 optimiser via `eval_objective` or search candidate optimisers into a local research archive |
| `rtz benchmark-optimiser` / `rtz compare-optimisers` | *Planned Phase A+ CLI (Level 2 / MetaBean)* | Evaluate optimisers with frozen NAUC normalisation on separate eval-count vs wall-clock tracks (held-out confirmation) |
| `rtz evolve-optimiser` | *Planned Phase A+ CLI (Level 2 / MetaBean)* | Bounded research-archive-only self-improvement step (never self-deploying; never alters evaluator, limits, or permissions) |

### Three Levels of Discovery & non-monetary lineage attribution

1. **Level 0 (Implementation):** faster execution schedules/lowerings for a fixed algorithm (**timing track only**).
2. **Level 1 (Algorithm):** new `.sbean` v1 / bounded JSON plans strictly reducing frozen integer work (**Lean-proved record track**).
3. **Level 2 (Optimiser / MetaBean):** `.obean` v1 search strategies using only the bounded `eval_objective` capability (**empirical optimiser benchmark track**, separate eval-count vs wall-clock scores with frozen NAUC normalisation; see [`docs/ADR.md`](ADR.md), ADR-011).

**Lineage attribution (anti-gaming):** downstream records may record an immutable lineage link back to the optimiser revision that seeded them, for transparent scientific credit only. Points remain unpaid with zero monetary value; **circular credit** and **unbounded recursive point amplification** are strictly forbidden—every award is deduplicated, bounded, and human-reviewed.

---

## 3. GitHub-native coordination protocol (low-load, outage-resilient)

To avoid hammering GitHub APIs or turning Issues into a noisy database:

1. **Compact task index (`rtz-task-index-v1`, target format):** workers poll one small static JSON file served from GitHub Pages (CDN-cached, **not** REST API calls) listing open race IDs, `spec_version`, `spec_sha256`, current incumbent cost, and digest URLs.
2. **Conditional HTTP (`ETag` / `If-None-Match`):** every pull client caches `ETag` and `Last-Modified`, sending `If-None-Match` so unchanged polls return `304 Not Modified` with negligible quota and bandwidth cost.
3. **Exponential backoff & jitter:** obey `Retry-After` and `X-RateLimit-Reset`, back off exponentially on `429`/`5xx`, and never retry tight loops.
4. **Batched publication:** maintainers publish reviewed `events/` decisions and updated `rtz-snapshot-v1` exports in periodic batches—**never** one commit, Pages deploy, or attestation run per search iteration.
5. **No per-iteration Issues or comments:** local search tries thousands of candidates offline; only a candidate that improves on a known incumbent (or reports a bug/reproduction) opens a single bounded GitHub Issue.
6. **Graceful GitHub outage degradation:** if GitHub API or Issues go down, the static CDN snapshot, local Lean checkers, `.sbean` validator, `rtz verify`, and local mirrors remain fully usable read-only.

---

## 4. Quantitative infrastructure & scale model

> **Planning estimate only — never assume unlimited free hosting.** Actual limits depend on GitHub's published terms at the time of operation and real artifact sizes.

**Assumptions behind the table (explicit, tunable):**
- Static snapshot + homepage average **250 KB compressed** per visit; 10 visits/month per active participant + 30% casual visitor traffic.
- Pull polling uses static Pages/CDN `rtz-task-index-v1` (**~10 KB**) with ~95% `304` hit rate; GitHub REST API calls only occur for issue submissions, PR reviews, and `gh attestation verify` (**~2 unauthenticated/cached API calls/hr** per 100 active participants at conservative polling, scaling linearly with active submitting/reviewing clients).
- Batched decision snapshots run ~1–4×/day during pilot (**~50–120 KB diff** in git per accepted batch); raw GPU traces and large proof archives move off-git to **Releases** (**~2 MB** per measured candidate bundle).
- Standard CI runs (~2 min per PR/batch across both repos); manual Pages deploy + attestation runs add ~3 min per published batch.

| Active participants | GitHub REST API calls/hr *(estimate)* | Pages bandwidth / month *(estimate)* | Repo Git growth / month *(compact ledger + metadata)* | Actions minutes / month *(estimate)* | Releases storage / month *(raw traces/bundles)* | Likely bottleneck & mitigation threshold |
|---:|---:|---:|---:|---:|---:|---|
| **100** | ~5–20 | ~1–3 GB | ~5–20 MB | ~150–400 min | ~0.1–0.5 GB | **None on GitHub Free/public.** Human review bandwidth is the real limit. |
| **1,000** | ~50–200 | ~10–30 GB | ~30–100 MB | ~600–1,500 min | ~1–5 GB | **Issue triage & review queue.** Batch snapshots (1–2×/day); enforce issue rate hygiene and recruit additional independent reviewers. |
| **10,000** | ~500–2,000 | ~100–300 GB *(approaching soft fair-use scrutiny)* | ~150–500 MB *(blobs hurt clones)* | ~2,500–6,000 min *(keep PR CI lightweight)* | ~10–50 GB | **GitHub Pages soft bandwidth (~100 GB/mo guideline) & unauthenticated REST limits (60/hr/IP).** Move `rtz-task-index-v1` and static mirrors onto secondary CDN/static hosts; serve read traffic solely from static assets + mirrors; keep large artifacts strictly in Releases/external CAS mirrors. |
| **100,000** | ~5,000–20,000 *(exceeds single-repo REST comfort)* | ~1–3 TB *(exceeds GitHub Pages pilot norms)* | ~1–3 GB *(requires history sharding / shallow clones)* | ~10,000–25,000 min *(requires careful batching)* | ~100–500 GB | **Hosting, triage, and git clone size.** Transition canonical public reads to federated static mirrors + dedicated CDN funding (still zero mandatory backend state), split ledger epochs (`events/epochs/YYYY-MM.jsonl`), add community-run verification mirrors, and keep Lean/GPU execution strictly federated across approved operators. |

**Key takeaway:** keep everything **pull-based, CDN-cacheable, batched, and mirrorable** from day one so scaling from 100 to 100,000 participants only requires adding static mirrors, ledger epochs, and human reviewers—never rewriting the scientific or cryptographic core.

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
