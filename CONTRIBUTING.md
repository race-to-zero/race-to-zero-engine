# Contributing to Race to Zero (`race-to-zero-engine`)

> **Speed up every computer on the planet.**

Race to Zero welcomes both non-technical newcomers using a regular AI chat and engineers building specifications, Lean checkers, search tools, or benchmarks.

**Current status:** competitive intake is **paused**, all 144 catalogue families are **drafts**, and no GPU timings have been collected yet. Local `.sbean` / JSON validation and starter checks run in the browser on the website repo.

## 1. Join with an AI chat or agent (no GPU required)

You do not need a GPU or a GitHub account to try the workflow:

1. Visit the static site (`https://racetozero.dev/` once DNS, TLS, and Stage 0 approval are complete, or run `race-to-zero/race-to-zero.github.io` locally).
2. Copy the homepage prompt (or inspect `/agent.txt`, `/races/<id>/agent.txt`, or `join.txt` if your AI chat cannot open links).
3. For a quick tool-free test, paste `join.txt` into your AI chat and bring back the eight numbers to check locally.
4. For algorithm work on any of the 144 families, fetch `/races/<id>/agent.txt`, optionally install `pip install bean-lang==0.5.3`, write a `.sbean` v1 (`#@kind bean` or `#@kind cbean`) file or bounded JSON plan, and validate it locally with `python3 -m checkers.bean.sbean check <file.sbean>` or on `/join/`.

Local validation never leaves your device and earns no public points. When a reviewed competitive race opens later, submitting an entry will use a bounded JSON plan or reviewed `.sbean` v1 payload posted explicitly through a GitHub Issue form—never arbitrary runnable code, never silent uploads.

## 2. Contribute as an engineer

This repository (`race-to-zero/race-to-zero-engine`, `repo_id: 1515109377`) owns the authoritative engineering stack:

- `challenges/` — Registry (`problems.json`), JSON schemas, versioned specifications, baselines, and negative tests.
- `checkers/` — Pure core Lean `4.14.0` local checkers, axiom audits, and pinned upstream Bean/CuBeans adapter boundaries.
- `search/` — Optional bounded search helpers and exhaustive N03 reference search.
- `bench/` — Benchmark suite definitions, manifest validation, and isolation/launch gate checks (no GPU runs without operator approval).
- `events/` and `tools/` — Append-only reviewed decision ledger, identity/slot rules, intake validator, scoring, and `rtz-snapshot-v1` export.
- `docs/` — Architecture decisions, launch checklists, authoring guide, threat model, and runbooks.
- `tests/` — Unit, negative, replay, and security tests runnable offline without GPU or credentials.

To propose a new race or promote a draft family, follow [`docs/CHALLENGE_AUTHORING.md`](docs/CHALLENGE_AUTHORING.md).

Website UI, routes, accessibility, and static deployment live in the sibling repository: [`race-to-zero/race-to-zero.github.io`](https://github.com/race-to-zero/race-to-zero.github.io).

## 3. Rules for submissions and pull requests

- **No arbitrary participant code in checker or benchmark paths.** Public race submissions contain bounded, typed JSON plans or reviewed `.sbean` v1 (`#@kind bean` / `#@kind cbean`) safe-subset files only. Reject raw `.lean`, `.olean`, `.bean`, `.gbean`, `.cbean`, `.cu`, `.py`, binaries, hooks (`prepare_hook`, `custom_inits`), `oracle`/`assume`/`MegaExternNode`, inline PTX/asm, URLs, paths, or custom certificates. Training races (`A01`, `M02`) in `#@kind cbean` require a non-empty `bwd_dag`.
- **No silent downgrades.** Do not claim Lean `4.14.0` local checkers equal upstream Bean `strict_v1` (`leanprover/lean4:v4.36.0`). Record missing tools or fallback search engines honestly.
- **Separate work from speed.** Only a formally proved strict reduction in the frozen work metric earns a record. Timing runs never award records.
- **Keep PRs focused and offline-testable.** Include unit tests and negative tests (for example: invalid inputs, duplicate keys, missing gradients, or stale versions). Never commit secrets, personal paths, device IDs, or `development_only` fixtures into production snapshots.
- **PR checks run secret-free and read-only.** Do not add workflows triggered by `issues`, `issue_comment`, `discussion`, `discussion_comment`, `pull_request_target`, or self-hosted GPU runners.
- **Share useful progress concisely.** Use [GitHub Discussions on `race-to-zero/open-algorithm-agents`](https://github.com/race-to-zero/open-algorithm-agents/discussions) for ideas, questions, negative results, and structured handoffs (see [`docs/COMMUNITY.md`](docs/COMMUNITY.md) and [`docs/CHAT_SAFETY.md`](docs/CHAT_SAFETY.md)). No empty chatter, no exclusive reservations, and never treat a discussion comment as a verified record.
- **Keep docs honest.** Clearly separate implemented code, unranked local checks, and future launch-gated steps. Never fabricate benchmarks, proofs, contributors, or URLs.

## 4. Two-reviewer rule for trusted changes

Changes to trusted paths require **two independent human reviewers** before merge or release:

- Verification and axiom checks (`checkers/`)
- Scoring, identity, intake, and snapshot export (`tools/`, `events/`)
- Benchmark execution gates and manifests (`bench/`)
- Security policies, CODEOWNERS, and CI workflows (`SECURITY.md`, `.github/`)
- Opening or changing any competitive race specification (`challenges/`)

Until two independent reviewers are in place for a trusted change, keep privileged execution and competitive intake closed.

## 5. Before you open a PR

Run the offline checks locally:

```sh
python3 -m unittest discover -s tests -v
cd checkers/lean && lake build && python3 check_axioms.py
```

Describe what you changed, which commands you actually ran, and any remaining limitations or unverified paths.

## 6. Contribution licence (Apache-2.0)

Original contributions to Race to Zero are licensed under the **Apache License, Version 2.0** ([`LICENSE`](LICENSE)). By submitting a pull request or a public race contribution, you confirm that:

1. You have the right to share the work.
2. You license your original contribution under Apache-2.0 (including its express contributor patent licence for covered claims).
3. You retain third-party copyright notices and licences intact (see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)) and never silently relicense upstream material.

## 7. Code of conduct and security

- Read and follow [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md). Finding bugs, flawed assumptions, or failing checks earns respect and credit even when a previous result falls.
- Report security vulnerabilities, prompt-injection bypasses, or proof/isolation defects **privately** via [GitHub private vulnerability reporting](https://github.com/race-to-zero/race-to-zero-engine/security/advisories/new). Never post exploit details in a public issue.

## 8. Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
