# ML263 (v1): Heavy-tailed multimodal variable-length sequence FLOP bin-packing across microbatch slots

- **Checker family:** `AttnFLOPBinPack` (`RaceToZero.Families.AttnFLOPBinPack`)
- **Soundness theorem:** `RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound`
- **Safe Bean block:** `attn_flop_binpack`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact weighted quadratic attention FLOP + pad + trunc cost
- **Baseline total:** 166799 | **Reference total:** 116674
- **Provenance:** Clean-room Apache-2.0 - Multimodal Heavy-Tailed Sequence Packing with Quadratic FLOP Ceilings (clean-room frontier extension)

## Executable Scope
Exact document-boundary-aware quadratic attention FLOP bin-packing with bounded truncation and per-bin quadratic load ceilings over 40/52/64 heavy-tailed multimodal sequences.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML263-1` | Tier 4 | 32626 | 22734 |
| `ML263-2` | Tier 4 | 54458 | 36366 |
| `ML263-3` | Tier 5 | 79715 | 57574 |
