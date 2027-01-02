# ML166 (v1): Gradient delta-stream lossless RLE compression

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkRleCodec_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact RLE run count
- **Baseline total:** 31 | **Reference total:** 13

## Executable Scope
Exact lossless RLE encoding of quantized gradient-delta streams across microbatch chunks (36/48/60 elements).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML166-1` | 7 | 3 |
| `ML166-2` | 13 | 7 |
| `ML166-3` | 11 | 3 |
