# ML252 (v1): Multi-pattern wide-bank Hopper/Blackwell WGMMA + transpose F2 SMEM swizzle

- **Checker family:** `BankFreeSwizzle` (`RaceToZero.Families.BankFreeSwizzle`)
- **Soundness theorem:** `RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)
- **Baseline total:** 640000 | **Reference total:** 120007

## Executable Scope
Wide invertible F2^{m x m} shared-memory swizzle layouts (m=9/10, 512-1024 words, 5-6 simultaneous 32/64-bank patterns, align_bits=2, zero padding on cases 2-3).

## Provenance
Clean-room wide-address multi-pattern F2 swizzle benchmark scaling beyond ML180-ML182 to 10-bit address spaces and 5-6 simultaneous WGMMA/transpose/64-bank patterns. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML252-1` | `Tier 4` | 160000 | 40001 |
| `ML252-2` | `Tier 4` | 320000 | 40003 |
| `ML252-3` | `Tier 5` | 160000 | 40003 |
