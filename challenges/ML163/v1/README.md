# ML163 (v1): Lossless KV-cache exponent-delta RLE codec

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkRleCodec_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact RLE run count
- **Baseline total:** 52 | **Reference total:** 23

## Executable Scope
Exact lossless RLE encoding of clustered KV-cache exponent-delta streams (32/48/64 tokens) minimizing emitted run count.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML163-1` | 10 | 5 |
| `ML163-2` | 16 | 6 |
| `ML163-3` | 26 | 12 |
