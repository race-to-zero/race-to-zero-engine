# ML197 (v1): 5D device-mesh (DP x TP x CP x PP x EP) hybrid MoE-dense sharding synthesis

- **Checker family:** `MeshShardingSynthesis` (`RaceToZero.Families.MeshShardingSynthesis`)
- **Soundness theorem:** `RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact total step cost units (compute + redistribution)
- **Baseline total:** 2616 | **Reference total:** 2279
- **Provenance:** Clean-room Apache-2.0 (Meta AutoParallel DeepSeek-V3 MoE & Megatron-Core 5D)

## Executable Scope
Exact 5D mesh ([2,2,2,2,2] to [4,4,2,2,2]) hybrid dense+MoE sharding over 12-20 nodes and 8 DTensor strategies/node under tight param and activation caps.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML197-1` | 668 | 619 |
| `ML197-2` | 895 | 750 |
| `ML197-3` | 1053 | 910 |
