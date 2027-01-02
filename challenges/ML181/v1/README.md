# ML181 (v1): Sub-byte FP4/BF16/FP32 multi-granule bank-free F2 swizzle

- **Checker family:** `BankFreeSwizzle` (`RaceToZero.Families.BankFreeSwizzle`)
- **Soundness theorem:** `RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)
- **Baseline total:** 280000 | **Reference total:** 60003

## Executable Scope
General invertible F2^{m x m} shared-memory swizzle layouts (m=7/8/9, 4-5 simultaneous access patterns) with exact bijectivity, alignment, and bank-conflict verification.

## Provenance
Clean-room sub-byte FP4/BF16/FP32 multi-granule shared-memory swizzle benchmark derived from Blackwell NVFP4/BF16 mixed-precision kernels and TileCert v0.5.5 (2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML181-1` | 40000 | 20000 |
| `ML181-2` | 80000 | 20001 |
| `ML181-3` | 160000 | 20002 |
