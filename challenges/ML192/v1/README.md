# ML192 (v1): Hierarchical 2-tier MoE expert placement and bounded Zipfian replication

- **Checker family:** `MoEExpertPlacementRouting` (`RaceToZero.Families.MoEExpertPlacementRouting`)
- **Soundness theorem:** `RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact synchronized tail-latency units
- **Baseline total:** 2922 | **Reference total:** 1467
- **Provenance:** Clean-room Apache-2.0 (DeepSeek-V3/R1 EPLB & Qwen3 Wide-EP)

## Executable Scope
Exact 2-tier MoE expert placement + bounded replication + zero-drop token routing across 4-8 GPUs, 2-4 nodes, 8-16 experts.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML192-1` | 518 | 259 |
| `ML192-2` | 919 | 489 |
| `ML192-3` | 1485 | 719 |
