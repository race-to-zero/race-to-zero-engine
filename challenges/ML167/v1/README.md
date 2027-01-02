# ML167 (v1): Block-causal attention-mask lossless RLE codec

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkRleCodec_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact RLE run count
- **Baseline total:** 47 | **Reference total:** 18

## Executable Scope
Exact lossless RLE encoding of flattened block-causal/sliding-window binary attention masks (32/48/64 bits).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML167-1` | 11 | 4 |
| `ML167-2` | 15 | 6 |
| `ML167-3` | 21 | 8 |
