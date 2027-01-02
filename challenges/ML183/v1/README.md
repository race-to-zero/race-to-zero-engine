# ML183 (v1): FlashAttention-3 Hopper ping-pong warp-specialized modulo schedule

- **Checker family:** `WarpSpecModuloSchedule` (`RaceToZero.Families.WarpSpecModuloSchedule`)
- **Soundness theorem:** `RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact modulo cost (II * 1000 + schedule_length)
- **Baseline total:** 63063 | **Reference total:** 51057

## Executable Scope
Cyclic software pipelining and producer-consumer warp specialization (8-20 ops, 3-5 warps) enforcing loop-carried dependencies, residue-level unit & SMEM liveness caps, per-warp register caps, and variable-latency warp isolation.

## Provenance
Clean-room cyclic warp-specialized modulo scheduling benchmark derived from FlashAttention-3 (2024) and Twill (OSDI 2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML183-1` | 14014 | 10012 |
| `ML183-2` | 21021 | 17019 |
| `ML183-3` | 28028 | 24026 |
