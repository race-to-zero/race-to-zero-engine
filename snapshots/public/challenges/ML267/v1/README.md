# ML267 (v1): Deep non-uniform tree-structured online-softmax / FlashDecoding partial-LSE merge (14/18/24 shards)

- **Checker family:** `HierarchicalMerge` (`RaceToZero.Families.HierarchicalMerge`)
- **Soundness theorem:** `RaceToZero.Families.HierarchicalMerge.checkHierarchicalMerge_sound`
- **Safe Bean block:** `merge_tree`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact transfer + logit-rescale + weighted-merge cost
- **Baseline total:** 14898 | **Reference total:** 12944
- **Provenance:** Clean-room Apache-2.0 - Multi-Node FlashDecoding Deep Partial-LSE Merge Trees (clean-room frontier extension)

## Executable Scope
Exact dyadic online-softmax (m,l,o) partial-LSE hierarchical merge trees over 14/18/24 non-uniform FlashDecoding KV shards across a 4-tier SM/NVLink/PCIe/RDMA fabric.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML267-1` | Tier 4 | 2882 | 2704 |
| `ML267-2` | Tier 4 | 4862 | 4427 |
| `ML267-3` | Tier 5 | 7154 | 5813 |
