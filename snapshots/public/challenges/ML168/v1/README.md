# ML168 (v1): LoRA adapter quantized delta bit-packing codec

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkBitPack_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact packed word transfers
- **Baseline total:** 21 | **Reference total:** 11

## Executable Scope
Exact lossless unsigned integer bit-packing of quantized LoRA adapter deltas (28x3b/32b, 40x4b/64b, 52x5b/64b) minimizing packed word count.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML168-1` | 6 | 3 |
| `ML168-2` | 6 | 3 |
| `ML168-3` | 9 | 5 |
