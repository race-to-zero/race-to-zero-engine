# ML180 (v1): Hopper/Blackwell TMA + ldmatrix + tcgen05 simultaneous F2 SMEM swizzle

- **Checker family:** `BankFreeSwizzle` (`RaceToZero.Families.BankFreeSwizzle`)
- **Soundness theorem:** `RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact swizzle score (max_conflict_way*10000 + pad_bytes*100 + xor_gates)
- **Baseline total:** 280000 | **Reference total:** 80003

## Executable Scope
General invertible F2^{m x m} shared-memory swizzle layouts (m=7/8/9, 4-5 simultaneous access patterns) with exact bijectivity, alignment, and bank-conflict verification.

## Provenance
Clean-room multi-pattern F2^{m x m} shared-memory swizzle benchmark derived from TileCert v0.5.5 (2026), FlashAttention-4 backward SMEM bottleneck, and Blackwell tcgen05 descriptors. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML180-1` | 40000 | 20001 |
| `ML180-2` | 80000 | 20001 |
| `ML180-3` | 160000 | 40001 |
