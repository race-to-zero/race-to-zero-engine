# ML185 (v1): DeepSeek MLA + fused GQA/RoPE multi-stage cyclic modulo schedule

- **Checker family:** `WarpSpecModuloSchedule` (`RaceToZero.Families.WarpSpecModuloSchedule`)
- **Soundness theorem:** `RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact modulo cost (II * 1000 + schedule_length)
- **Baseline total:** 89089 | **Reference total:** 54093

## Executable Scope
Cyclic software pipelining and producer-consumer warp specialization (8-20 ops, 3-5 warps) enforcing loop-carried dependencies, residue-level unit & SMEM liveness caps, per-warp register caps, and variable-latency warp isolation.

## Provenance
Clean-room multi-stage cyclic modulo scheduling benchmark derived from DeepSeek-V3 MLA fused attention kernels and Twill (OSDI 2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML185-1` | 22022 | 11022 |
| `ML185-2` | 30030 | 18034 |
| `ML185-3` | 37037 | 25037 |
