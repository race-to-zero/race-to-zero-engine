# ML184 (v1): FlashAttention-4 Blackwell 3-role (TMA + tcgen05 + correction) modulo schedule

- **Checker family:** `WarpSpecModuloSchedule` (`RaceToZero.Families.WarpSpecModuloSchedule`)
- **Soundness theorem:** `RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact modulo cost (II * 1000 + schedule_length)
- **Baseline total:** 89089 | **Reference total:** 44056

## Executable Scope
Cyclic software pipelining and producer-consumer warp specialization (8-20 ops, 3-5 warps) enforcing loop-carried dependencies, residue-level unit & SMEM liveness caps, per-warp register caps, and variable-latency warp isolation.

## Provenance
Clean-room Blackwell 3-role warp-specialized cyclic modulo benchmark derived from FlashAttention-4 (2026) and Twill (OSDI 2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML184-1` | 21021 | 10012 |
| `ML184-2` | 30030 | 14020 |
| `ML184-3` | 38038 | 20024 |
