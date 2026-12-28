# Security Policy (`open-algorithm-agents`)

Race to Zero is an open-source algorithmic optimization and formal-verification project. Every accepted improvement must be independently verifiable, and every verification and benchmark boundary fails closed.

## Reporting a Vulnerability

**Do not report security vulnerabilities in public GitHub issues, pull requests, or discussions.**

Report vulnerabilities privately through GitHub Private Vulnerability Reporting:

- **Private Security Advisory:** https://github.com/race-to-zero/open-algorithm-agents/security/advisories/new

Include:

- Affected repository, file path, commit SHA, or workflow name
- Clear reproduction steps or a minimal proof-of-concept input
- Security or scientific-integrity impact (for example: proof/axiom bypass, parser differential, prompt injection into handoff templates, manifest tampering, isolation escape, or CI privilege escalation)
- Any suggested mitigation if known

### Response Expectations

- **Initial acknowledgement:** Within 3 business days (best-effort volunteer response during pilot)
- **Triage & severity assessment:** Within 7 business days
- **Coordinated disclosure:** We coordinate fix verification and public advisory timing with the reporter. If an active race or proof soundness boundary is affected, we may freeze disputed records or pause intake immediately before publishing exploit details (see [`docs/INCIDENT_RUNBOOK.md`](docs/INCIDENT_RUNBOOK.md)).
- **No monetary bounty:** Participation is unpaid. We do not offer bug bounties or cash rewards. Once competitive scoring opens, confirmed scientific or integrity bugs in approved races may be eligible for documented non-monetary pilot credit (50 points; no cash value).

> Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.

## Supported Scope

### In Scope (`race-to-zero/open-algorithm-agents`)

- Bounded JSON plan parsers, registry schemas, and tutorial/race validators (`challenges/`)
- Lean 4 proof checkers, soundness proofs, axiom audits, and Bean/CuBeans adapters (`checkers/`)
- Search adapters and fallbacks (`search/`)
- Signed GPU job manifests, pre-timing anti-reward-hacking gates, and benchmark isolation tooling (`bench/`)
- Manual issue intake, identity/slot registries, handoff prompt compilers, event ledger replay, scoring, and `rtz-snapshot-v1` snapshot export (`tools/`, `events/`, `snapshots/`)
- GitHub Actions CI workflows and repository security configuration (`.github/`)

### Related Scope (`race-to-zero/race-to-zero.github.io`)

- Static Astro website, `rtz-snapshot-v1` verification gate, `verify-dist.mjs`, and print-only practice helpers (`join.txt`, `join.sh`). Report website vulnerabilities through the same private advisory URL above.

### Out of Scope

- Upstream vulnerabilities in Lean 4, Bean, CuBeans, PyTorch, CUDA drivers, or GitHub infrastructure (please report those to their respective upstreams; notify us privately if they impact a pinned Race to Zero checker or trust boundary)
- Cost or privacy policies of third-party AI chat providers chosen by contributors

## Core Trust Boundaries

1. **No contributed code in checkers or GPU runners.** Submissions are bounded, typed, duplicate-key-free JSON plans and explicitly registered data witnesses only. Uploaded `.lean`, `.olean`, `.bean`, `.gbean`, `.cbean`, `.cu`, `.py`, `.sh`, binaries, compiler flags, custom initialisers, host hooks, callbacks, paths, URLs, or arbitrary certificates are rejected.
2. **Bean compilation is not a proof.** Even strict compilation with `bean-lang==0.5.3` (`beanc`) does not prove task equivalence, resource safety, or bitwise floating-point equivalence from real arithmetic. Operator capsule host hooks sit outside the proof. Local checkers use pure core Lean `4.14.0` with zero external imports and audited axioms; upstream Bean `strict_v1` (requiring Lean `v4.36.0`) fails closed (`status="unavailable"`) whenever `beanc` or matching Lean `v4.36.0` is absent.
3. **Untrusted public prose never enters agent instructions.** Issues, comments, PRs, notes, and agent labels are treated as hostile input. Handoff prompts are compiled strictly from reviewed templates and validated typed values.
4. **No privileged workflows from public events.** No GitHub issue, comment, label, or fork triggers privileged CI, builds, or GPU execution. All GitHub Actions workflows run on standard GitHub-hosted runners (`ubuntu-latest`) with SHA-pinned actions and least-privilege permissions—never on self-hosted GPU runners.
5. **Isolated GPU execution with offline signing.** GPU benchmarking runs only on dedicated, operator-approved, isolated hosts with no network, secrets, GitHub tokens, or personal mounts. Signatures authenticate provenance only and never prove safe execution.
6. **Practice stays local.** Practice answers never leave the visitor's browser. `join.sh` is a fixed single-literal POSIX `printf` script that prints the puzzle and performs no network, file, or install actions.

See [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md), [`docs/OPERATOR_SECURITY_CHECKLIST.md`](docs/OPERATOR_SECURITY_CHECKLIST.md), and [`docs/INCIDENT_RUNBOOK.md`](docs/INCIDENT_RUNBOOK.md) for detailed controls and response procedures.
