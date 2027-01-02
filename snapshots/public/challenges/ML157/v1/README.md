# ML157 (v1): Sparse MoE routing multi-pair load graph

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkMultiPathPlan_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total multi-pair directed path weight
- **Baseline total:** 302 | **Reference total:** 192

## Executable Scope
Exact multi-pair directed routing over sparse MoE dispatch/combine load graphs (12/14/16 nodes, 4/5/6 token-expert query pairs).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML157-1` | 74 | 44 |
| `ML157-2` | 99 | 67 |
| `ML157-3` | 129 | 81 |
