# ML251 (v1): Multimodal diversity-weighted RLVR curriculum coreset selection

- **Checker family:** `SubmodularCoreset` (`RaceToZero.Families.SubmodularCoreset`)
- **Soundness theorem:** `RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact integer graph-cut regret
- **Baseline total:** 15395 | **Reference total:** 6824

## Executable Scope
Exact nonmonotone submodular graph-cut coreset selection (36/42/48 items, 6/7/8 domains) under cardinality and per-domain min/max quotas.

## Provenance
Clean-room multimodal RLVR curriculum coreset benchmark with tight heterogeneous per-domain quotas across 36-48 items and 6-8 domains. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML251-1` | `Tier 4` | 3752 | 1675 |
| `ML251-2` | `Tier 4` | 4725 | 2307 |
| `ML251-3` | `Tier 5` | 6918 | 2842 |
