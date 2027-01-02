# ML216 (v1): Hybrid Attention+SSM RadixGraph prefix eviction (agentic branching)

- **Checker family:** `HybridRadixCacheEviction` (`RaceToZero.Families.HybridRadixCacheEviction`)
- **Soundness theorem:** `RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound`
- **Safe Bean v2 block:** `hybrid_radix_cache` (`hbm_dram_hybrid`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recompute + DRAM promotion cost
- **Baseline total:** 2305 | **Reference total:** 1733

## Executable Scope
Exact two-tier HBM/DRAM RadixGraph eviction for multi-turn agentic hybrid Attention+SSM serving traces (14/18/22 nodes).

## Provenance
- **Source benchmark:** Premix / PEEK (2026) hybrid LLM serving traces
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room dependency-aware HBM/DRAM RadixGraph eviction benchmark grounded in Premix (2026) hybrid Attention+SSM prefix caching.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML216-1` | INTERMEDIATE (Tier 2) | 585 | 466 |
| `ML216-2` | ADVANCED (Tier 3) | 664 | 474 |
| `ML216-3` | FRONTIER (Tier 4) | 1056 | 793 |
