# ML250 (v1): High-cardinality LLM pretraining deduplication submodular coreset selection

- **Checker family:** `SubmodularCoreset` (`RaceToZero.Families.SubmodularCoreset`)
- **Soundness theorem:** `RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact integer graph-cut regret
- **Baseline total:** 12045 | **Reference total:** 3568

## Executable Scope
Exact nonmonotone submodular graph-cut coreset selection (34/40/46 items, 5/6/6 domains) under cardinality and per-domain min/max quotas.

## Provenance
Clean-room high-cardinality nonmonotone submodular graph-cut deduplication coreset benchmark scaling to 34-46 items across 5-6 data domains. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML250-1` | `Tier 4` | 2874 | 949 |
| `ML250-2` | `Tier 4` | 4167 | 1185 |
| `ML250-3` | `Tier 5` | 5004 | 1434 |
