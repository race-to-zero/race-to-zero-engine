# ML148 (v1): Multi-level streaming norm & high-dynamic-range logit merge

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 1993 | **Reference total:** 1482

## Executable Scope
Exact dyadic online-softmax merge trees dominated by high-dynamic-range logit rescaling shifts across 6/8/10 streaming shards.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML148-1` | 459 | 337 |
| `ML148-2` | 634 | 491 |
| `ML148-3` | 900 | 654 |
