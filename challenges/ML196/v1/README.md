# ML196 (v1): 4D device-mesh (DP x TP x CP x PP) long-context AutoParallel sharding synthesis

- **Checker family:** `MeshShardingSynthesis` (`RaceToZero.Families.MeshShardingSynthesis`)
- **Soundness theorem:** `RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact total step cost units (compute + redistribution)
- **Baseline total:** 2597 | **Reference total:** 1955
- **Provenance:** Clean-room Apache-2.0 (Meta AutoParallel & Hugging Face Ultra-Scale Playbook)

## Executable Scope
Exact 4D mesh ([2,2,2,2] to [4,4,2,2]) sharding over 12-20 nodes, 7 strategies/node, modeling tight activation-memory budgets across sequence-length shifts.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML196-1` | 640 | 598 |
| `ML196-2` | 876 | 625 |
| `ML196-3` | 1081 | 732 |
