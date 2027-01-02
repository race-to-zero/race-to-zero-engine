# ML195 (v1): 3D device-mesh (DP x TP x CP) joint forward-backward DTensor sharding synthesis

- **Checker family:** `MeshShardingSynthesis` (`RaceToZero.Families.MeshShardingSynthesis`)
- **Soundness theorem:** `RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact total step cost units (compute + redistribution)
- **Baseline total:** 2299 | **Reference total:** 1880
- **Provenance:** Clean-room Apache-2.0 (Meta AutoParallel & TorchTitan)

## Executable Scope
Exact 3D mesh ([2,2,2] to [4,4,2]) joint forward-backward DTensor sharding over 10-18 nodes, 6 strategies/node, with forbidden Replicate->Partial edges.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML195-1` | 526 | 480 |
| `ML195-2` | 779 | 594 |
| `ML195-3` | 994 | 806 |
