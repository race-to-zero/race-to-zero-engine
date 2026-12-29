# Third-Party Notices

This repository (`race-to-zero/race-to-zero-engine`, `repo_id: 1515109377`) contains original Race to Zero code, specifications, proof checkers, documentation, and tooling alongside pinned references to upstream open-source projects.

## Original Race to Zero work

- **Licence:** Apache License, Version 2.0 ([`LICENSE`](LICENSE))
- **Applies to:** Original Race to Zero code, challenge specifications, schemas, Lean 4 local checkers, Python tooling, benchmark harness scaffolding, event ledger format, snapshot exporter, and documentation.
- **Copyright:** Copyright 2026 Race to Zero contributors.
- Original Race to Zero material is distinct from third-party fonts and upstream references listed below. Race to Zero does not relicense third-party components.

## Bundled fonts (sibling website repository)

Font files are bundled in the sibling repository `race-to-zero/race-to-zero.github.io`, not in this repository. They are listed here so both repositories carry a matching inventory:

| Font | Files (in `race-to-zero.github.io`) | Licence | Copyright & Source |
|---|---|---|---|
| **Space Grotesk Bold** | `public/fonts/SpaceGrotesk_700Bold.ttf`, `public/fonts/OFL-SpaceGrotesk.txt` | SIL Open Font License 1.1 | Copyright 2020 The Space Grotesk Project Authors (`https://github.com/floriankarsten/space-grotesk`) |
| **Roboto Regular & Bold** | `public/fonts/roboto/Roboto_400Regular.ttf`, `public/fonts/roboto/Roboto_700Bold.ttf`, `public/fonts/roboto/OFL.txt` | SIL Open Font License 1.1 | Copyright 2011 The Roboto Project Authors (`https://github.com/googlefonts/roboto-classic`) |

## Pinned upstream references (not vendored)

Exact metadata lives in [`checkers/bean/upstream_pins.json`](checkers/bean/upstream_pins.json). Neither upstream repository is vendored in this repository.

| Project | Repository / PyPI | Pinned Version / Commit | Licence | Role |
|---|---|---|---|---|
| **Bean** (`v0.5.3`) | [`Chokyotager/Bean`](https://github.com/Chokyotager/Bean) · PyPI `bean-lang==0.5.3` | `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7` | MIT | Upstream language, compiler (`beanc`, `dependencies = []`), `strict_v1` verifier (targets `leanprover/lean4:v4.36.0`), and autodiff backend. Optional `bean` extra in `pyproject.toml`. Note: upstream `VERIFICATION_REPORT.md` header still reads `v0.4.0`. Local checkers use pure core Lean `4.14.0`. |
| **CuBeans** | [`Chokyotager/CuBeans`](https://github.com/Chokyotager/CuBeans) · PyPI `cubeans==0.1.0a1` | `99bbba880dfc271e740c230f0dfe268a6eadc125` | MIT | Upstream evolutionary schedule/kernel optimiser (`PT-EMC` + `MAP-Elites`, incl. PR #1 `4b9441b0`/`9dfd6bf2` + `dd25878a` replica-exchange sign fix), kernel library, and spec catalogue. Not installed locally in this CPU-only environment. |

Note: Lean `4.14.0` is used as a local build tool for pure-core local checkers with zero external Lean package imports. Upstream Bean `v0.5.3` (`bean-lang==0.5.3`) requires Lean `v4.36.0`, so `strict_v1` integration fails closed until matching Lean `v4.36.0` is pinned, built, and smoke-tested together. Direct `LICENSE` inspection at pinned checkout is still required before importing or redistributing any `Bean` or `CuBeans` files.

## Catalogue research references

`challenges/registry/problems.json` lists 21 external catalogue and benchmark identifiers as research leads only (detailed in [`challenges/BENCHMARK_INVENTORY.md`](challenges/BENCHMARK_INVENTORY.md)). No code, weights, datasets, or problem scripts have been copied from them, and Race to Zero asserts no automatic licence clearance or equivalence.

Preliminary licence observations recorded in [`challenges/BENCHMARK_INVENTORY.md`](challenges/BENCHMARK_INVENTORY.md) (all unpinned, require direct inspection before reuse):

- `ScalingIntelligence/KernelBench` (`kb`) — MIT License.
- `meta-pytorch/tritonbench` (`tb`) — BSD 3-Clause License.
- `flashinfer-ai/flashinfer-trace` (`fi`) — Apache License 2.0.
- `gpu-mode/reference-kernels` (`gm`) — **June 9 Researcher Reciprocity License** (Open RAIL adaptation). **Warning:** contains reciprocity restrictions and is **not** standard MIT/Apache-2.0. Do not reuse or redistribute files without explicit founder and legal review.

## Pre-release dependency audit requirement

Core Python tooling in this repository uses the Python standard library only (`dependencies = []` in [`pyproject.toml`](pyproject.toml)).

Before any **competitive release**, maintainers must audit every dependency at its exact pinned version—including:

- Any optional Python packages enabled for search or benchmarking (`dev`, `bench`, `search` extras such as `pytest`, `numpy`, `torch`).
- Any npm packages locked in `race-to-zero/race-to-zero.github.io/package-lock.json`.
- Any external benchmark suite, kernel reference, or dataset imported into a versioned race.
- Upstream `Bean` and `CuBeans` licence texts and commit SHAs if and when installed into an isolated builder.

Record the exact version, commit hash, licence identifier, attribution text, and modification notice before activation.
