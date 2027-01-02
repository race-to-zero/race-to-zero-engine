# ML253 (v1): Deep FA-4 backward and MLA warp-specialized cyclic modulo schedule

- **Checker family:** `WarpSpecModuloSchedule` (`RaceToZero.Families.WarpSpecModuloSchedule`)
- **Soundness theorem:** `RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact modulo cost (II * 1000 + schedule_length)
- **Baseline total:** 159159 | **Reference total:** 94098

## Executable Scope
Deep cyclic warp-specialized modulo scheduling (22/26/32 ops, 6-7 warps, 5-6 functional units, delta=1..3 recurrences) under strict residue-level SMEM/unit caps and variable-latency warp isolation.

## Provenance
Clean-room deep cyclic modulo scheduling benchmark scaling beyond ML183-ML185 to 22-32 ops, 6-7 warps, and multi-iteration barrier recurrences. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML253-1` | `Tier 4` | 46046 | 26028 |
| `ML253-2` | `Tier 4` | 49049 | 28030 |
| `ML253-3` | `Tier 5` | 64064 | 40040 |
