# ML143 (v1): FlashAttention split-K online-softmax merge tree

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 3055 | **Reference total:** 2515

## Executable Scope
Exact dyadic online-softmax (m,l,o) split-K merge trees across 6/8/10 heterogeneous SM-cluster KV shards.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML143-1` | 644 | 552 |
| `ML143-2` | 1115 | 907 |
| `ML143-3` | 1296 | 1056 |
