# ML223 (v1): Variable-size ABA prefix caching for tool-use RLVR rollouts

- **Checker family:** `PrefixTreeBatchSchedule` (`RaceToZero.Families.PrefixTreeBatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound`
- **Safe Bean v2 block:** `prefix_tree_batch` (`rlvr_prefix_dbc`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact quadratic suffix-attention + prefix recompute cost
- **Baseline total:** 17161 | **Reference total:** 12867

## Executable Scope
Exact micro-batch partitioning and variable-size Adaptive Block Allocation (ABA) prefix caching under tight GPU memory caps where Belady's MIN is suboptimal.

## Provenance
- **Source benchmark:** psRL ABA/DBC tool-use RLVR (2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room variable-size ABA prefix caching benchmark modeling tool-use RLVR rollout trees with heterogeneous prefix block footprints.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML223-1` | INTERMEDIATE (Tier 2) | 3560 | 2639 |
| `ML223-2` | ADVANCED (Tier 3) | 5752 | 4180 |
| `ML223-3` | FRONTIER (Tier 4) | 7849 | 6048 |
