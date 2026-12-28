# Governance & Continuity Plan

> **Speed up every computer on the planet.** · **Don't trust us. Verify every discovery yourself.**

Race to Zero must remain scientifically trustworthy and forkable even if its founder steps away, loses account access, or disagrees with the community.

---

## 1. Separation of powers (five distinct roles)

Never collapse these five roles into a single account, workflow, or key:

| Role | Who holds it | What it can do | What it cannot do |
|---|---|---|---|
| **1. Permissionless discovery** | Anyone (human or AI agent) | Fetch specs, search locally, propose bounded JSON / `.sbean` v1 ideas | Cannot approve records, alter specs, merge code, or run on approved GPUs |
| **2. Independent verification** | Anyone (local replay) + two independent human reviewers for trusted merges | Replay Lean proofs, verify digests/checkpoints, file bug reports (50 pts) | Cannot unilaterally change scoring rules or sign release checkpoints |
| **3. Approved hardware execution** | Explicitly appointed GPU operators on isolated dedicated hosts | Execute signed benchmark manifests and sign paired timing reports with their own asymmetric key | Cannot award records, modify Lean checkers, or self-certify `reproduced` status |
| **4. Public evidence publication** | Release stewards running manual `workflow_dispatch` builds & attestations | Publish reviewed `rtz-snapshot-v1`, checkpoints, and static Pages builds | Cannot alter past accepted events without a linked reversal or rewrite external witnesses unnoticed |
| **5. Canonical project governance** | Maintainers listed in `.github/CODEOWNERS` (currently `@Chokyotager` as initial founder owner pending second reviewer) | Approve new race versions, appoint/remove reviewers and operators, rotate/revoke keys | Cannot fabricate proofs or stop anyone from forking under Apache-2.0 |

---

## 2. Core governance processes

- **Maintainer onboarding:** add trusted contributors only after a track record of reviewed PRs, security awareness, and accurate verification work. Update `.github/CODEOWNERS` via PR with explicit maintainer sign-off and require 2FA with offline recovery codes.
- **Independent reviewer appointment:** trusted changes (`checkers/`, `tools/`, `events/`, `bench/`, `challenges/`, `transparency/`, `comms/`, `SECURITY.md`, `.github/`) require **two independent human reviewers** before competitive intake or privileged execution opens. Record reviewer handles publicly; never appoint a second account owned by the same person.
- **Specification approval:** promote a draft family into a versioned race only after completing [`docs/CHALLENGE_AUTHORING.md`](CHALLENGE_AUTHORING.md)—frozen inputs, deterministic scorer, sound Lean checker + axiom audit, negative tests, licence review (see `challenges/BENCHMARK_INVENTORY.md`, notably the reciprocity licence warning on `gpu-mode/reference-kernels`), and explicit maintainer sign-off.
- **GPU operator admission & removal:** require written host consent, dedicated isolated hardware (never personal machines or public Actions self-hosted runners), agreed daily budget (proposed default: 2 GPU-h/day), and tested stop/quarantine procedures. Remove an operator immediately on isolation failure, false reporting, or revoked consent; mark past single-operator claims `quarantined` and preserve audit history.
- **Key rotation & revocation:** generate signing keys offline (`hybrid-ed25519-ml-dsa-65` recommended default; zero private keys in git). Record key IDs, validity windows, and revocations publicly in `transparency/keys/keyring.json`. Rotating a key appends a new public entry signed/attested in a reviewed release; revoking a compromised key invalidates future checkpoints signed by it and triggers audit of recent entries.
- **Emergency suspension:** any maintainer can immediately pause intake (`intake_paused: true`), revoke active job manifests, quarantine a host, or roll back Pages to the last known-good commit following [`docs/INCIDENT_RUNBOOK.md`](INCIDENT_RUNBOOK.md).
- **Dispute resolution:** disputes live publicly in one thread tied to the entry ID (`RTZ-NNNNNN`) and `spec_version`. Freeze disputed awards while rechecking proofs, axioms, numerical tolerances, or paired timings. Resolved disputes append a linked `reinstated`, `withdrawn`, or `superseded` event and recheck descendants. Never erase history or punish good-faith bug reporters.

---

## 3. Founder-disappearance continuity test & recovery plan

Ask this test question before every major milestone: **“If the founder disappeared tomorrow with zero notice, could the community keep verifying past records, pause unsafe paths, fork cleanly, and rebuild the entire site?”**

| Scenario | Recovery step |
|---|---|
| **GitHub account inaccessible / founder absent** | Any contributor or reviewer already holds a full Apache-2.0 clone of both repositories (code, `challenges/`, `checkers/`, `events/`, `snapshots/`, `transparency/keys/keyring.json`, `transparency/checkpoints/`). Two-plus maintainers should be onboarded before opening competitive races so branch administration does not depend on one account. |
| **Repository deleted or taken down** | Restore from any independent git mirror. Verify commit integrity and compare `events/ledger.jsonl` + `latest.checkpoint` against third-party witnessed checkpoints to ensure zero rollback or tampering. |
| **Signing key lost or unrotated** | Publish a succession announcement on the canonical fork with a **new offline `hybrid-ed25519-ml-dsa-65` keypair** (`keyring.json`), keeping old public keys archived as read-only historical verifiers for older signed checkpoints while refusing new signatures from the retired/lost key. |
| **Hosting provider migration (off GitHub Pages)** | Build `race-to-zero.github.io` on any static host (any CDN, S3-compatible bucket, self-hosted nginx, or alternative Git Pages) with `PUBLIC_SITE_ORIGIN` set to the new origin. Run `npm ci && npm run sync-snapshot && npm test && npm run build`. Update `/agent.txt` and DNS if applicable. |
| **Full reconstruction from public evidence** | From a clean checkout with zero credentials: (1) verify `events/ledger.jsonl` and `latest.checkpoint` via `rtz log verify`, (2) replay proofs via `checkers/lean/` (`lake build && python3 check_axioms.py`) and `rtz verify <ID> --replay-lean`, (3) rebuild leaderboard, scores, and `rtz-snapshot-v1` via `rtz reconstruct` and `python3 -m tools.export_snapshot`, and (4) rebuild the static website with `npm run build` (`verify-dist.mjs`). |

### Continuity readiness checklist (honest current state)

- [x] Both repositories licensed Apache-2.0 with zero proprietary lock-in or mandatory backend services.
- [x] Offline-verifiable `events/ledger.jsonl`, SHA-256 manifests, RFC 6962 Merkle root, and `rtz reconstruct` / `rtz log verify` implemented.
- [x] `PUBLIC_SITE_ORIGIN` parameterises homepage prompt, canonical links, and `sitemap.xml` cleanly for hosting migrations.
- [ ] Onboard at least **one additional independent maintainer / reviewer** (`CODEOWNERS` currently lists `@Chokyotager` alone; required before opening competitive races).
- [ ] Establish at least **one independent external git mirror and external checkpoint witness** operated by a separate party.
- [ ] Document an offline continuity escrow / key-succession note before rotating into production signing keys.

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
