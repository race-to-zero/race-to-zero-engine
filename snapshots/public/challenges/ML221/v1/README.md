# ML221 (v1): Heavy-tailed multimodal text+vision sequence packing

- **Checker family:** `AttnFLOPBinPack` (`RaceToZero.Families.AttnFLOPBinPack`)
- **Soundness theorem:** `RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound`
- **Safe Bean v2 block:** `attn_flop_binpack` (`quad_trunc_pack`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact weighted quadratic attention FLOP + pad + trunc cost
- **Baseline total:** 51543 | **Reference total:** 40792

## Executable Scope
Exact bimodal multimodal (image-tile + text) sequence packing under strict per-bin quadratic load caps and heterogeneous truncation budgets (20/26/34 docs).

## Provenance
- **Source benchmark:** Multimodal dynamic sequence packing (2025-2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room heavy-tailed multimodal sequence packing benchmark capturing mixed vision+text token dispersion.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML221-1` | INTERMEDIATE (Tier 2) | 9015 | 7037 |
| `ML221-2` | ADVANCED (Tier 3) | 17533 | 13678 |
| `ML221-3` | FRONTIER (Tier 4) | 24995 | 20077 |
