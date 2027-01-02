# ML264 (v1): Deep branching agentic RLVR rollout tree batch scheduling with uneven depth and branch sharing

- **Checker family:** `PrefixTreeBatchSchedule` (`RaceToZero.Families.PrefixTreeBatchSchedule`)
- **Soundness theorem:** `RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound`
- **Safe Bean block:** `prefix_tree_batch`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact quadratic suffix-attention + prefix recompute cost
- **Baseline total:** 32071 | **Reference total:** 26493
- **Provenance:** Clean-room Apache-2.0 - Deep Branching Agentic RLVR / GRPO Rollout Scheduling (clean-room frontier extension)

## Executable Scope
Exact atomic semantic-group micro-batch partitioning and dynamic prefix block caching over 42/54/68 agentic RLVR rollouts, 12/15/18 uneven-depth shared prefixes, and 20/26/32 groups.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML264-1` | Tier 4 | 7980 | 6613 |
| `ML264-2` | Tier 4 | 9837 | 7952 |
| `ML264-3` | Tier 5 | 14254 | 11928 |
