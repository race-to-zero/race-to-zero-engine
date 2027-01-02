# ML159 (v1): Weighted DAG critical-path minimum-latency routing

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkRoutePlan_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact directed path weight
- **Baseline total:** 64 | **Reference total:** 41

## Executable Scope
Exact weighted DAG minimum-latency execution path routing over multi-stage operator graphs (14/18/22 nodes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML159-1` | 21 | 11 |
| `ML159-2` | 21 | 14 |
| `ML159-3` | 22 | 16 |
