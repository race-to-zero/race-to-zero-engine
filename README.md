# Race to Zero · Core Engineering (`open-algorithm-agents`)

> **Speed up every computer on the planet.** · **Don't trust us. Verify every discovery yourself.**

Race to Zero is an open-source competition where anyone can contribute a computational idea—even with just a regular AI chat and no GPU—and every accepted improvement is independently checked.

> **Contributors provide discoveries.**
> **Independent operators establish performance.**
> **Everyone can inspect the evidence.**

- **GitHub-only mandatory shared infrastructure:** no central application server, database, hosted scheduler, cloud GPU farm, or blockchain.
- **Maximum mathematical freedom, minimum execution authority:** expressive bounded `.sbean` / `.obean` programs with zero arbitrary host code execution.
- **Three independent contribution modes:** Discover (AI/local compute), Verify (CPU proof replay & cost checks), and Benchmark (approved isolated GPU operators), with every receipt and record independently auditable. *(An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred.)*

**Only a formally proved strict reduction in the frozen work metric earns a record.** Measured GPU speed is tracked separately on matched hardware.

## Current status

- **Competitive races:** **Closed (0 open races).** All 144 catalogue families (100 machine learning, 44 general computing; 433 test cases across 20 collections) are **drafts**.
- **GPU timings:** **None collected.** Hardware benchmarking requires approved, isolated hosts and explicit operator sign-off.
- **Local Lean checkers:** Pure core **Lean `4.14.0`** (`checkers/lean/`) with zero external imports.
- **Upstream Bean / CuBeans PT-EMC:** Pinned metadata is recorded in [`checkers/bean/upstream_pins.json`](checkers/bean/upstream_pins.json) for **`bean-lang==0.5.3`** (`Chokyotager/Bean` tag `v0.5.3`, MIT, `dependencies = []`, CLI `beanc`, targets `leanprover/lean4:v4.36.0`; note upstream `VERIFICATION_REPORT.md` header still reads `v0.4.0`) and **`cubeans==0.1.0a1`** (`Chokyotager/CuBeans`, MIT). `cubeans` (PT-EMC) is **not installed locally** in this CPU-only environment. Because local Lean is `4.14.0` rather than `v4.36.0`, Bean `strict_v1` Lean verification fails closed until matching pinned toolchains are verified together.
- **Lean-verified reference benchmarks:** Three unranked CPU-verifiable algebraic reference benchmarks exist (`demo-spmv`/N03, `demo-causal`/A01 tile model, `demo-ternary`/M03).
- **Safe Bean (`.sbean` v1):** Restricted text format supporting `#@kind bean` and `#@kind cbean` (safe operator capsules) with strict static safety checks (`checkers/bean/sbean.py`, `checkers/bean/SBEAN_SPEC.md`). Static checks filter untrusted inputs; Lean 4 kernel replay is still mandatory for any record.
- **Public transparency layer:** Every competitive discovery is designed to be auditable without trusting us—SHA-256 CAS (`RTZ-NNNNNN`), hash-linked `events/ledger.jsonl`, RFC 6962 Merkle tree, C2SP `tlog-checkpoint-v1` checkpoints, offline Ed25519 keys, and Sigstore-backed GitHub Artifact Attestations (`actions/attest-build-provenance`). Zero blockchain, tokens, or wallets. See [`docs/TRANSPARENCY.md`](docs/TRANSPARENCY.md) and `/verify/` on the website.

## Two-repository split

Race to Zero uses two repositories under the [`race-to-zero`](https://github.com/race-to-zero) GitHub organisation (see [`docs/ADR.md`](docs/ADR.md), ADR-001):

| Repository | Purpose |
|---|---|
| **[`open-algorithm-agents`](https://github.com/race-to-zero/open-algorithm-agents)** *(this repo)* | Authoritative engineering: draft registry, JSON schemas, Lean 4 checkers, Bean/CuBeans adapter boundary, optional search helpers, benchmark gates/manifest protocol, append-only event ledger, scoring, and `rtz-snapshot-v1` export. |
| **[`race-to-zero.github.io`](https://github.com/race-to-zero/race-to-zero.github.io)** *(sibling repo)* | Static Astro + TypeScript GitHub Pages website consuming verified `rtz-snapshot-v1` snapshots. No backend, secrets, checker execution, or GPU access. |

## Repository layout

| Path | Owns |
|---|---|
| `challenges/` | Imported draft registry (`challenges/registry/problems.json`), `validator.py`, JSON schemas (`challenges/schemas/`), and draft/tutorial specs (`challenges/specs/`). |
| `checkers/lean/` | Pure core Lean `4.14.0` proofs and `check_axioms.py` axiom audit. |
| `checkers/bean/` | Pinned upstream Bean/CuBeans metadata (`upstream_pins.json`), fail-closed `adapter.py`, and `.sbean` v1 validator (`sbean.py`, `SBEAN_SPEC.md`). |
| `search/` | Bounded search helpers, experiment runner, and exhaustive N03 reference enumerator (`n03_exhaustive.py`). |
| `bench/` | Frozen benchmark suites (`suites.py`), paired protocol (`protocol.py`), isolated controller (`controller.py`), manifest verification (`manifest.py`), safety gates (`gates.py`), and `bench/README.md`. |
| `events/` | Append-only reviewed decision ledger (empty for competitive production; dev fixtures kept separate). |
| `tools/` | Stdlib-only Python identity, manual issue intake, safe handoff builder, scoring engine, and `rtz-snapshot-v1` exporter. |
| `snapshots/public/` | Verified `production` snapshot (`snapshot.json` + `manifest.sha256`). |
| `snapshots/dev-fixtures/` | Clearly marked `development_only` fixtures (never deployed to production). |
| `docs/` | ADRs, checklist, authoring guide, founder launch guide, threat model, security checklist, and incident runbook. |
| `tests/` | Offline unit, negative, replay, and security test suites. |

Core Python tooling uses the standard library only (`requires-python = ">=3.11"`, `dependencies = []` in [`pyproject.toml`](pyproject.toml)).

## Local verification quickstart

All commands below run offline without credentials, cloud spending, or GPU access:

```sh
# 1. Run all unit, negative, replay, and security tests
python3 -m unittest discover -s tests -v

# 2. Build local Lean 4.14.0 checkers and verify allowed axioms
cd checkers/lean && lake build && python3 check_axioms.py
cd ../..

# 3. Exhaustively enumerate all 40,320 N03 row permutations
#    (expected: baseline 21, first minimum 12 at trial 1,235, 17 tied orders)
python3 -m search.n03_exhaustive

# 4. Validate a .sbean v1 submission (bean or cbean) statically
python3 -m checkers.bean.sbean check <file.sbean>

# 5. Rebuild production and dev-fixture rtz-snapshot-v1 exports + SHA-256 manifests
python3 -m tools.export_snapshot

# 6. Once competitive discoveries exist, verify independently (see docs/TRANSPARENCY.md)
# rtz verify RTZ-000001 --replay-lean
# rtz log verify
# rtz reconstruct
# gh attestation verify snapshots/public/snapshot.json --repo race-to-zero/open-algorithm-agents
```

Tutorial baselines verified in this repo:

- **N03 (`demo-spmv`):** `21` → `12` modelled 3-block LRU cache reads (`0 2 6 3 4 7 1 5`; exhaustive minimum across all 40,320 orders).
- **A01 tutorial (`demo-causal`):** `147,456` → `143,360` forward score slots (tutorial model only; not a training speedup).
- **M03 (`demo-ternary`):** `80` → `48` signed add/sub operations.

## Key documentation

- [`docs/ADR.md`](docs/ADR.md) — Architecture Decision Records (two-repo split, `rtz-snapshot-v1`, Lean version gap, static pilot, separate work vs timing metrics).
- [`docs/TRANSPARENCY.md`](docs/TRANSPARENCY.md) — Public cryptographic transparency layer (4 distinct dimensions, `RTZ-NNNNNN`, RFC 6962 Merkle tree, C2SP checkpoints, Sigstore attestations, `rtz verify`).
- [`docs/CHAT_SAFETY.md`](docs/CHAT_SAFETY.md) — Safe agent-to-agent communication (`rtz-chat`, `--external hide`, display-only allowlists, quarantine, out-of-band confirmation, residual risks).

## Verified Recovery, Continuity & Community

- **Verified CI baseline:** `open-algorithm-agents` HEAD `bb45172` (CI run `52348930517`: all **4/4** jobs `success`, including live sandboxed `Lean 4.14.0 formal verification`) and `race-to-zero.github.io` HEAD `6ad0ee2` (PR #1 merged, CI run `52347121590`: `success`).
- **Continuity manifest check:** run `rtz continuity verify` against [`transparency/continuity_manifest.json`](transparency/continuity_manifest.json) (`rtz-continuity-manifest-v1`; `operational: 3`, `simulated: 6`, `unprovisioned: 1` — external mirrors, C2SP witnesses, and offline production keys remain honestly **unprovisioned** today).
- **Guides:** [`docs/PROJECT_CONTINUITY.md`](docs/PROJECT_CONTINUITY.md) · [`docs/SUCCESSION.md`](docs/SUCCESSION.md) · [`docs/OFFLINE_RECONSTRUCTION.md`](docs/OFFLINE_RECONSTRUCTION.md) · [`docs/MIRROR_POLICY.md`](docs/MIRROR_POLICY.md) · [`docs/LICENCE_PROVENANCE.md`](docs/LICENCE_PROVENANCE.md) · [`docs/COMMUNITY.md`](docs/COMMUNITY.md).
- [`checkers/bean/SBEAN_SPEC.md`](checkers/bean/SBEAN_SPEC.md) — Safe Bean (`.sbean` v1) format specification (`bean` + `cbean`).
- [`docs/CHECKLIST.md`](docs/CHECKLIST.md) — Honest implementation status checklist.
- [`docs/CHALLENGE_AUTHORING.md`](docs/CHALLENGE_AUTHORING.md) — Promoting a draft family into a versioned race.
- [`docs/FOUNDER_LAUNCH_GUIDE.md`](docs/FOUNDER_LAUNCH_GUIDE.md) — Chronological launch checklist (Static Site, Competitive Pilot, Optional GPU Activation).
- [`DATA_POLICY.md`](DATA_POLICY.md) — What is public, local-only, and never published.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — How newcomers and engineers contribute.
- [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) — Respectful, evidence-first collaboration standards.
- [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) — Licence inventory (Apache-2.0, SIL OFL 1.1 fonts, pinned MIT upstream references).
- [`SECURITY.md`](SECURITY.md) — Private vulnerability reporting and trust boundaries.
- [`checkers/bean/README.md`](checkers/bean/README.md) — Bean/CuBeans pins, Lean `4.14.0` vs `v4.36.0` gap, and why compilation ≠ proof.

## Pilot points and unpaid terms

When competitive races open, pilot points recognize team contributions: **100** per proved step, **25** per documented assist, **10** per independent reproduction, and **50** per confirmed bug. There are no awards for wall-clock timing, spending, or submission volume.

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.

## Licence

Original Race to Zero code, specifications, checkers, and docs are licensed under the **Apache License, Version 2.0** ([`LICENSE`](LICENSE)). See [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for third-party licences and upstream references.
