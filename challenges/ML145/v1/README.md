# ML145 (v1): Skewed prefix+suffix attention online-softmax merge

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 3417 | **Reference total:** 2546

## Executable Scope
Exact dyadic online-softmax merge trees combining heavy shared-prefix KV shards with light suffix shards (6/8/10 shards).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML145-1` | 730 | 463 |
| `ML145-2` | 1164 | 929 |
| `ML145-3` | 1523 | 1154 |
