# ML217 (v1): Queue-informed multi-tenant HBM/DRAM prefix-graph tiering

- **Checker family:** `HybridRadixCacheEviction` (`RaceToZero.Families.HybridRadixCacheEviction`)
- **Soundness theorem:** `RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound`
- **Safe Bean v2 block:** `hybrid_radix_cache` (`hbm_dram_hybrid`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recompute + DRAM promotion cost
- **Baseline total:** 3272 | **Reference total:** 2566

## Executable Scope
Exact two-tier HBM/DRAM RadixGraph eviction across interleaved multi-tenant prompt/tool trees with asymmetric promotion costs.

## Provenance
- **Source benchmark:** PEEK (2026) queue-informed radix caching
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room multi-tenant HBM/DRAM prefix-graph tiering benchmark inspired by PEEK (2026) queue-informed radix caching.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML217-1` | INTERMEDIATE (Tier 2) | 826 | 585 |
| `ML217-2` | ADVANCED (Tier 3) | 1121 | 923 |
| `ML217-3` | FRONTIER (Tier 4) | 1325 | 1058 |
