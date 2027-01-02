# ML256 (v1): High-expert-count (24-48) Zipfian heavy-skew wide-EP MoE placement and routing

- **Checker family:** `MoEExpertPlacementRouting` (`RaceToZero.Families.MoEExpertPlacementRouting`)
- **Soundness theorem:** `RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact synchronized GPU tail-latency makespan
- **Baseline total:** 10382 | **Reference total:** 6483

## Executable Scope
Wide-EP MoE placement + zero-drop integer flow routing (24/36/48 experts, 8/12/16 GPUs, 4 nodes, tight per-replica capacity caps and high inter-node penalty beta_inter=14..18).

## Provenance
Clean-room high-expert-count (24-48 experts) Zipfian heavy-skew wide-EP MoE placement and routing benchmark scaling beyond ML192-ML194. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML256-1` | `Tier 4` | 3216 | 3144 |
| `ML256-2` | `Tier 4` | 3176 | 1759 |
| `ML256-3` | `Tier 5` | 3990 | 1580 |
