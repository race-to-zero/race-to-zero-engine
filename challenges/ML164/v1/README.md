# ML164 (v1): Sparse SwiGLU activation RLE lossless codec

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkRleCodec_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact RLE run count
- **Baseline total:** 40 | **Reference total:** 7

## Executable Scope
Exact lossless RLE encoding of sparse neural activation streams with long zero runs (32/48/64 lanes).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML164-1` | 10 | 3 |
| `ML164-2` | 12 | 1 |
| `ML164-3` | 18 | 3 |
