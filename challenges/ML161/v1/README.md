# ML161 (v1): Instruction-selection DAG DP covering path

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkRoutePlan_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact directed path weight
- **Baseline total:** 71 | **Reference total:** 56

## Executable Scope
Exact instruction-selection DAG DP minimum-cycle lowering path across multi-pattern fused/unfused IR graphs (14/17/22 nodes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML161-1` | 21 | 18 |
| `ML161-2` | 23 | 22 |
| `ML161-3` | 27 | 16 |
