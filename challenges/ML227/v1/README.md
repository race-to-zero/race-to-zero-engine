# ML227 (v1): Nonmonotone submodular graph-cut coreset selection with domain quotas

- **Checker family:** `SubmodularCoreset` (`RaceToZero.Families.SubmodularCoreset`)
- **Soundness theorem:** `RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound`
- **Safe Bean v2 block:** `submodular_coreset` (`graph_cut_quota`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact integer graph-cut regret
- **Baseline total:** 6429 | **Reference total:** 1695

## Executable Scope
Exact nonmonotone submodular graph-cut coreset selection (18/24/30 items, 3/4/5 domains) under cardinality and per-domain min/max quotas.

## Provenance
- **Source benchmark:** QSGS / BRIEF coreset selection (2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room nonmonotone submodular graph-cut coreset selection benchmark grounded in QSGS (2026) and BRIEF (2026).

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML227-1` | INTERMEDIATE (Tier 2) | 715 | 350 |
| `ML227-2` | ADVANCED (Tier 3) | 2311 | 605 |
| `ML227-3` | FRONTIER (Tier 4) | 3403 | 740 |
