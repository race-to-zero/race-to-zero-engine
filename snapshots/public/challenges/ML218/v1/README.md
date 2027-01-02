# ML218 (v1): Deep Gated-DeltaNet + full-attention KV/recurrent-state eviction

- **Checker family:** `HybridRadixCacheEviction` (`RaceToZero.Families.HybridRadixCacheEviction`)
- **Soundness theorem:** `RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound`
- **Safe Bean v2 block:** `hybrid_radix_cache` (`hbm_dram_hybrid`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recompute + DRAM promotion cost
- **Baseline total:** 3522 | **Reference total:** 1863

## Executable Scope
Exact two-tier RadixGraph eviction with high recurrent-state-to-KV size ratios (6x-10x) across deep 4-level hybrid trees.

## Provenance
- **Source benchmark:** Premix / Gated DeltaNet hybrid serving (2025-2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room high-state-ratio hybrid Gated-DeltaNet + attention cache eviction benchmark grounded in Premix (2026).

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML218-1` | INTERMEDIATE (Tier 2) | 800 | 382 |
| `ML218-2` | ADVANCED (Tier 3) | 1128 | 718 |
| `ML218-3` | FRONTIER (Tier 4) | 1594 | 763 |
