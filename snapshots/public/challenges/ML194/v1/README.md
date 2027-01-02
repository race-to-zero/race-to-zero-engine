# ML194 (v1): Asymmetric-bandwidth multi-cluster MoE placement under heterogeneous GPU slot caps

- **Checker family:** `MoEExpertPlacementRouting` (`RaceToZero.Families.MoEExpertPlacementRouting`)
- **Soundness theorem:** `RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact synchronized tail-latency units
- **Baseline total:** 9798 | **Reference total:** 3819
- **Provenance:** Clean-room Apache-2.0 (Weave & Megatron-Core Parallel Folding)

## Executable Scope
Exact asymmetric-bandwidth MoE placement across 3-4 nodes (6-12 GPUs, 10-18 experts) with heterogeneous per-GPU slot capacities and 6x-8x IB/NVLink cost ratio.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML194-1` | 2018 | 925 |
| `ML194-2` | 3025 | 1443 |
| `ML194-3` | 4755 | 1451 |
