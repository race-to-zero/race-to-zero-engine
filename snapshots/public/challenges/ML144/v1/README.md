# ML144 (v1): Ring-attention multi-rank LSE hierarchical merge

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 5014 | **Reference total:** 3750

## Executable Scope
Exact dyadic online-softmax merge trees over ring-topology multi-rank attention shards (6/8/10 ranks) with hop-distance transfer penalties.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML144-1` | 1004 | 860 |
| `ML144-2` | 1646 | 1184 |
| `ML144-3` | 2364 | 1706 |
