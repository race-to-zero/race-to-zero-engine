# ML160 (v1): Multi-hop RAG knowledge-graph multi-query routing

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkMultiPathPlan_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total multi-pair directed path weight
- **Baseline total:** 371 | **Reference total:** 231

## Executable Scope
Exact multi-pair directed shortest-hop routing over weighted multi-hop RAG retrieval graphs (12/15/18 nodes, 5/6/7 query pairs).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML160-1` | 83 | 51 |
| `ML160-2` | 126 | 75 |
| `ML160-3` | 162 | 105 |
