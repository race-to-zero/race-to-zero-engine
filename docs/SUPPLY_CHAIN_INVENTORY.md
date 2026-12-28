# Race to Zero · Supply-Chain Inventory & Pinning Policy

This document tracks Race to Zero's pinned software supply chain, deterministic SBOM generation (`tools/sbom.py`), reproducible build/rollback procedures, and TUF architecture evaluation for any future signed participant client.

## 1. Current Verified Dependency Inventory (CPU Pilot)

Generated offline and reproducibly with `python3 -m tools.sbom --format cyclonedx` (zero network fetches, zero timestamps, zero random UUIDs):

| Component | Source / Package | Pinned Version / Revision | Licence | Status / Caveats |
|---|---|---|---|---|
| **Bean** | `Chokyotager/Bean` (`bean-lang`) | `0.5.3` / `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` | MIT | Pure stdlib wheel (0 deps); installed locally. Wheel omits `lean/` workspace. |
| **CuBeans** | `Chokyotager/CuBeans` (`cubeans`) | `0.1.0a1` / `1e50b009b4e177789c77592bb48b115f80156b9e` | MIT | `not_installed_cpu_only`; direct upstream checkout verification pending before executable use. |
| **Lean (checkers)** | `checkers/lean/lean-toolchain` | `leanprover/lean4:v4.14.0` | Apache-2.0 | Standalone zero-Mathlib checkers (`N03`, `A01Tutorial`, `M03`, `A01Training`). |
| **Lean (Bean strict_v1)** | `upstream_pins.json` | `leanprover/lean4:v4.36.0` | Apache-2.0 | **Version gap vs host `4.14.0`:** strict Bean verification fails closed (`status="unavailable"`). |
| **Python runtime** | `pyproject.toml` | `>=3.11` (runtime dependencies: `[]`) | PSF-2.0 | Core engineering, verification, registry, SBOM, and optimiser code is pure stdlib. Optional extras: `dev`, `bench`, `search`, `bean`. |
| **Node / npm (site repo)** | `race-to-zero.github.io/package.json` & `package-lock.json` | Node `22.23.4`; direct deps: `astro`, `@astrojs/check`, `@playwright/test`, `typescript`, `vitest` | Apache-2.0 (site) | Lockfile SHA-256 captured dynamically by `tools/sbom.py` when sibling repo is present. |
| **GitHub Actions** | `.github/workflows/*.yml` (both repos) | Full 40-char immutable commit SHAs | Upstream | Enforced fail-closed by `python3 -m tools.sbom --check`; floating tags (`@v4`, `@main`) fail CI. |
| **GPU toolchains** | CUDA / PyTorch GPU | `not_installed_or_disabled_cpu_pilot` | N/A | Zero GPU drivers, CUDA kernels, or paid cloud runners in the CPU pilot. |

## 2. Production Pinning Policy

1. **40-character immutable SHAs everywhere:** Every external GitHub Action (`uses:`), upstream git dependency (Bean, CuBeans), and dataset revision must pin a full 40-char commit SHA. Floating tags (`@main`, `@v4`, `@latest`) are rejected by `tools/sbom.py --check`.
2. **External keys only (zero inline trust roots):** Agent instruction manifests (`challenges/schemas/agent-instruction-manifest.schema.json`) strictly forbid inline `public_key`, `signing_key`, `private_key`, and `keyring` fields. Signatures must be verified strictly against an out-of-band pinned keyring.
3. **Lockfiles & offline installs:** Website builds use `npm ci` with pinned Node `22.23.4` and `package-lock.json`. Engineering core requires zero mandatory third-party `pip` packages.
4. **No contributed scripts on trusted paths:** Upstream benchmark harnesses, PR-submitted code, and participant artefacts are never executed in CI, verification, or GPU worker contexts.

## 3. Reproducible Build & Rollback Procedures

- **SBOM verification:** Run `python3 -m tools.sbom --check` locally and in read-only PR CI. Re-run `--format cyclonedx` on two consecutive invocations to confirm byte-for-byte reproducibility (timestamps and random UUIDs are intentionally omitted).
- **Snapshot integrity:** Public snapshots (`snapshots/public/snapshot.json`) are rebuilt deterministically from `challenges/registry/problems.json`, `challenges/contracts/races.json`, and reviewed append-only event records, paired with SHA-256 digests and transparency checkpoints.
- **Website rollback:** GitHub Pages deploys only `dist/` from a protected reviewed revision via separate read-only build and protected deploy jobs. Retain the last-good deployment so rollback reverts cleanly without mutating event history.
- **Event / record rollback:** Never delete or rewrite append-only events. Record reversals as linked `reversal` / `correction` events, rebuild snapshots, recompute contributor points, and flag descendant entries for recheck.
- **Key compromise rollback:** Rotate the out-of-band keyring, revoke affected job manifests, suspend unverified entries signed under the compromised key ID, and re-verify dependent artefacts from frozen inputs.

## 4. TUF (The Update Framework) Evaluation for Future Client Distribution

Race to Zero's pilot is **server-free and browser-only** (no downloadable participant client). If a future opt-in local search client is distributed, adopt **The Update Framework (TUF)** via an established, audited implementation rather than custom cryptography:

- **Why TUF fits:** Separates `root`, `targets`, `snapshot`, and `timestamp` roles so a compromised online build/mirror server cannot forge arbitrary client binaries, replay stale manifests (rollback attacks), or withhold revocation updates (freeze attacks).
- **Threshold signing & rotation:** Keep `root` keys offline with multi-party threshold approval (aligned with our two-reviewer gate) and short-lived online `timestamp`/`snapshot` keys.
- **Key rule:** **Zero custom cryptographic protocols.** Reuse audited implementations (e.g., `python-tuf` / Sigstore ecosystems) pinned by version and hash, and only after explicit founder approval and external security review.

## 5. Upstream PR & Dependency Review Gate

Every dependency bump or workflow SHA update requires:
1. Two independent reviewer sign-offs on changes to trusted verification, scoring, CI workflows, signing, or release tooling.
2. Licence check verifying compatibility with Apache-2.0 (flagging non-permissive or reciprocity licences such as `gpu-mode/reference-kernels`'s June 9 Researcher Reciprocity License before any asset reuse).
3. Secret-free, read-only GitHub-hosted standard PR CI passing `python3 -m tools.sbom --check`, `python3 -m challenges.registry.validator`, and unit tests.
4. No self-hosted GPU runners connected to public repositories.
