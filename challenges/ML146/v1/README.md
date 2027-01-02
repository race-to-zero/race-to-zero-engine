# ML146 (v1): GQA shared-KV hierarchical reduction tree

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 3081 | **Reference total:** 2452

## Executable Scope
Exact dyadic online-softmax merge trees for grouped-query attention shared-KV memory-bank hierarchies (6/8/10 shards).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML146-1` | 628 | 548 |
| `ML146-2` | 855 | 611 |
| `ML146-3` | 1598 | 1293 |
