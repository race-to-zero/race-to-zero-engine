# ML220 (v1): Cross-bin quadratic-load-balanced sequence packing

- **Checker family:** `AttnFLOPBinPack` (`RaceToZero.Families.AttnFLOPBinPack`)
- **Soundness theorem:** `RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound`
- **Safe Bean v2 block:** `attn_flop_binpack` (`quad_trunc_pack`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact weighted quadratic attention FLOP + pad + trunc cost
- **Baseline total:** 31885 | **Reference total:** 26052

## Executable Scope
Exact sequence packing + truncation under strict per-bin quadratic attention load caps enforcing multi-rank step balance (18/24/30 docs).

## Provenance
- **Source benchmark:** Balance-aware post-training packing (2025)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room cross-bin quadratic-load-balanced packing benchmark derived from balance-aware LLM post-training literature.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML220-1` | INTERMEDIATE (Tier 2) | 5450 | 4144 |
| `ML220-2` | ADVANCED (Tier 3) | 9507 | 7626 |
| `ML220-3` | FRONTIER (Tier 4) | 16928 | 14282 |
