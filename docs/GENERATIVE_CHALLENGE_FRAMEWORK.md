# Generative Challenge Framework

Race to Zero replaces static, manually exhaustible benchmarks with deterministic, reproducible challenge generators backed by formal Lean 4.14.0 verification and explicit difficulty tiers.

> **Core Principle:** *"Race to Zero exists to discover computational improvements that were previously unknown. Every challenge must reward genuine discovery, every result must withstand independent verification, and every contribution should expand what humanity can compute."*

## 1. Deterministic Generators (`tools/challenge_generator.py`)

Every generator is pure Python stdlib, takes an explicit `seed`, `generator_version`, and typed parameters, and computes a canonical SHA-256 **`generator_digest`** over `(generator_id, generator_version, race_id, spec_version, seed, parameters, cases)`.

| Generator ID | `.sbean` Block | Verifier Family | Default Contract Scope |
|---|---|---|---|
| `LinearTransformGenerator` | `dag` (`linear`) | `ArithmeticCircuit` | `mathematical_subproblem` |
| `BilinearArithGenerator` | `dag` (`arith`) | `ArithmeticCircuit` | `mathematical_subproblem` |
| `BitwiseSynthesisGenerator` | `bitdag` | `BitwiseCircuit` | `mathematical_subproblem` |
| `MemoryPebblingGenerator` | `memsched` | `MemorySchedule` | `scheduling_abstraction` |
| `PermutationCacheGenerator` | `perm_schedule` | `PermutationCache` | `scheduling_abstraction` |
| `TropicalCircuitGenerator` | `tropdag` | `TropicalCircuit` | `mathematical_subproblem` |
| `CommScheduleGenerator` | `commsched` | `CommunicationSchedule` | `scheduling_abstraction` |

Each emitted package includes full provenance metadata (`difficulty_tier`, `discovery_level`, `contract_classification`, `executable_scope_note`, `validity_constraints`, `input_domain`, `numerical_model`, `correctness_theorem`, `work_metric`, `resource_model`, `verification_strategy`, `lower_bound_strategy`, `held_out_confirmation_envelope`) alongside naive textbook baselines (never weakened) and strictly better shipped reference `.sbean` v2 plans (`0 pts`).

## 2. Progressive Difficulty Ladder (`Tier 0`–`Tier 5`)

| Tier | Name | Role |
|---|---|---|
| `0` | `tutorial_onboarding` | Local unranked practice (`N03`, `A01`, `M03`) |
| `1` | `entry_discovery` | Small open problems solvable quickly on CPU |
| `2` | `intermediate_combinatorial` | Structured reuse and scheduling beyond trivial greedies |
| `3` | `research_frontier` | Brute force stalls; structural/algebraic insight required |
| `4` | `deep_structural` | Coupled multi-output or tight-capacity frontier problems |
| `5` | `open_mathematical_challenge` | Long-horizon conjectures and lower-bound frontiers |

## 3. Dedicated `H07 v2` Successor (`generate_h07_v2_successor`)

`H07 v2` escalates beyond `H07 v1` (`6/10/14` inputs, `4/8/12` muls) into **coupled exact-integer 2D bilinear rotation blocks** (`rotation_counts=(4, 5, 6)`, `12/14/16` inputs, `8/10/12` outputs, naive `16/20/24` muls vs exact Gauss `12/15/18` muls, zero division over $\mathbb{Z}$, `ops <= 100` so chunked pure-core Lean 4.14.0 replay stays under `5s` at `8 GiB` `RLIMIT_AS`).

## 4. Staging-Only Automatic Replenishment (`tools/replenishment.py`)

`run_replenishment_staging()` reads `saturation_registry.json` and `equivalence_registry.json`, detects replenishment triggers:
- `formally_closed` (`PROVEN_OPTIMAL`)
- `verifier_limited` (`VERIFIER_LIMITED`)
- `search_plateau` (`SEARCH_PLATEAU` without a formal lower bound)
- `tier_1_shortage` / `tier_3_4_shortage`

Candidates are written strictly into isolated `challenges/staged_successors/<RACE_ID>/v<NEXT_VER>/` with a `replenishment_report.json` (`"auto_activated": false`), canonical non-duplication fingerprinting, and projected tier-balance telemetry. **Automatic activation is strictly disabled**: independent Lean verification and founder/maintainer review are required before any staged successor enters `challenges/open_races.json`.
