# ML219 (v1): Document-boundary-aware pretraining sequence packing with truncation

- **Checker family:** `AttnFLOPBinPack` (`RaceToZero.Families.AttnFLOPBinPack`)
- **Soundness theorem:** `RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound`
- **Safe Bean v2 block:** `attn_flop_binpack` (`quad_trunc_pack`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact weighted quadratic attention FLOP + pad + trunc cost
- **Baseline total:** 36725 | **Reference total:** 27363

## Executable Scope
Exact document-boundary-aware sequence bin packing + bounded truncation minimizing quadratic attention FLOPs, padding waste, truncation penalty, and active bins (18/24/32 docs).

## Provenance
- **Source benchmark:** SPFHP / FCP pretraining sequence packing (2024-2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room pretraining sequence packing benchmark grounded in SPFHP and FCP document-boundary-aware packing literature.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML219-1` | INTERMEDIATE (Tier 2) | 4819 | 3682 |
| `ML219-2` | ADVANCED (Tier 3) | 12270 | 9205 |
| `ML219-3` | FRONTIER (Tier 4) | 19636 | 14476 |
