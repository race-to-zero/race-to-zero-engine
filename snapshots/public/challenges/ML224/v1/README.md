# ML224 (v1): Deep multi-turn GRPO micro-batch scheduling with skewed group sizes

- **Checker family:** `PrefixTreeBatchSchedule` (`RaceToZero.Families.PrefixTreeBatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound`
- **Safe Bean v2 block:** `prefix_tree_batch` (`rlvr_prefix_dbc`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact quadratic suffix-attention + prefix recompute cost
- **Baseline total:** 16038 | **Reference total:** 12767

## Executable Scope
Exact atomic semantic-group micro-batching with heterogeneous group sizes (1-4 rollouts) and high prefix sharing across deep multi-turn GRPO rollouts.

## Provenance
- **Source benchmark:** psRL / veRL multi-turn GRPO (2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room skewed-group multi-turn GRPO rollout micro-batch scheduling benchmark grounded in psRL (2026).

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML224-1` | INTERMEDIATE (Tier 2) | 3106 | 2473 |
| `ML224-2` | ADVANCED (Tier 3) | 6047 | 4959 |
| `ML224-3` | FRONTIER (Tier 4) | 6885 | 5335 |
