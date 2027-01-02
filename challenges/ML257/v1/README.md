# ML257 (v1): Tight-memory 3D/4D TPxCPxPPxFSDP collective sharding synthesis

- **Checker family:** `MeshShardingSynthesis` (`RaceToZero.Families.MeshShardingSynthesis`)
- **Soundness theorem:** `RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact compute + collective redistribution cost
- **Baseline total:** 4730 | **Reference total:** 3460

## Executable Scope
3D/4D TPxCPxPPxFSDP sharding synthesis (22/26/30 fwd+bwd graph operators, 8/9/10 strategies/node, 6-8 activation cuts, forbidden transitions, 20-26% memory slack over fully-sharded floor).

## Provenance
Clean-room tight-memory 3D/4D TPxCPxPPxFSDP collective sharding synthesis benchmark scaling beyond ML195-ML197 to 22-30 nodes and 8-10 strategies per node. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML257-1` | `Tier 4` | 1359 | 879 |
| `ML257-2` | `Tier 4` | 1563 | 1034 |
| `ML257-3` | `Tier 5` | 1808 | 1547 |
