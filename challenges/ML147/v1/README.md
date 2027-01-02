# ML147 (v1): Heterogeneous NVLink/PCIe/RDMA latency-weighted softmax tree

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 5131 | **Reference total:** 4060

## Executable Scope
Exact dyadic online-softmax merge trees over three-tier NVLink/PCIe/RDMA interconnect penalty matrices (6/8/10 shards).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML147-1` | 909 | 766 |
| `ML147-2` | 1499 | 1131 |
| `ML147-3` | 2723 | 2163 |
