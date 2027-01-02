# ML193 (v1): Capacity-bounded multi-node MoE expert replication and zero-drop flow splitting

- **Checker family:** `MoEExpertPlacementRouting` (`RaceToZero.Families.MoEExpertPlacementRouting`)
- **Soundness theorem:** `RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact synchronized tail-latency units
- **Baseline total:** 2520 | **Reference total:** 1083
- **Provenance:** Clean-room Apache-2.0 (MoETuner & DeepSeek-R1 LPLB)

## Executable Scope
Exact 2-tier MoE placement + zero-drop routing with active per-replica capacity caps (rep_cap=130..160) across 8-12 GPUs and 2-4 nodes.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML193-1` | 415 | 231 |
| `ML193-2` | 1000 | 476 |
| `ML193-3` | 1105 | 376 |
