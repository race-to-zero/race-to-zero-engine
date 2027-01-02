# ML262 (v1): Deep multi-turn agentic prefix-tree + sliding-window + Mamba-state hybrid KV cache eviction

- **Checker family:** `HybridRadixCacheEviction` (`RaceToZero.Families.HybridRadixCacheEviction`)
- **Soundness theorem:** `RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound`
- **Safe Bean block:** `hybrid_radix_cache`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact recompute + DRAM promotion cost
- **Baseline total:** 8216 | **Reference total:** 4048
- **Provenance:** Clean-room Apache-2.0 - Hybrid Attention+SSM Agentic Radix-KV Serving Traces (clean-room frontier extension)

## Executable Scope
Exact two-tier HBM/DRAM prefix-tree + sliding-window + Mamba-state checkpoint eviction over 28/34/40 nodes and 28/34/40 agentic multi-turn requests.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML262-1` | Tier 4 | 1335 | 918 |
| `ML262-2` | Tier 4 | 4217 | 1565 |
| `ML262-3` | Tier 5 | 2664 | 1565 |
