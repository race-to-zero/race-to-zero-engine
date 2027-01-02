# ML182 (v1): Dual-architecture NVIDIA 32-bank + AMD CDNA4 64-bank F2 swizzle

- **Checker family:** `BankFreeSwizzle` (`RaceToZero.Families.BankFreeSwizzle`)
- **Soundness theorem:** `RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)
- **Baseline total:** 280000 | **Reference total:** 80004

## Executable Scope
General invertible F2^{m x m} shared-memory swizzle layouts (m=7/8/9, 4-5 simultaneous access patterns) with exact bijectivity, alignment, and bank-conflict verification.

## Provenance
Clean-room dual-architecture 32-bank + 64-bank simultaneous F2 swizzle benchmark derived from TileCert v0.5.5 cross-vendor ncu/rocprofv3 hardware validation (2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML182-1` | 40000 | 20000 |
| `ML182-2` | 80000 | 20003 |
| `ML182-3` | 160000 | 40001 |
