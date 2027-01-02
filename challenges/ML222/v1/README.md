# ML222 (v1): Agentic RLVR/GRPO shared-prefix micro-batching with Dynamic Block Caching

- **Checker family:** `PrefixTreeBatchSchedule` (`RaceToZero.Families.PrefixTreeBatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound`
- **Safe Bean v2 block:** `prefix_tree_batch` (`rlvr_prefix_dbc`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact quadratic suffix-attention + prefix recompute cost
- **Baseline total:** 14120 | **Reference total:** 10873

## Executable Scope
Exact semantic-group atomic micro-batching + Dynamic Block Caching for agentic RLVR/GRPO reasoning trees under token and prefix memory caps.

## Provenance
- **Source benchmark:** psRL agentic RLVR/GRPO (2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room RLVR/GRPO shared-prefix micro-batching and Dynamic Block Caching benchmark derived from psRL (2026).

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML222-1` | INTERMEDIATE (Tier 2) | 3633 | 3015 |
| `ML222-2` | ADVANCED (Tier 3) | 4053 | 3029 |
| `ML222-3` | FRONTIER (Tier 4) | 6434 | 4829 |
