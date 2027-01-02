# ML165 (v1): Quantized weight residual bit-packing codec

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkBitPack_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact packed word transfers
- **Baseline total:** 24 | **Reference total:** 14

## Executable Scope
Exact lossless unsigned integer bit-packing of quantized weight residuals (24x4b/32b, 36x5b/32b, 48x6b/64b) minimizing packed word count.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML165-1` | 6 | 3 |
| `ML165-2` | 10 | 6 |
| `ML165-3` | 8 | 5 |
