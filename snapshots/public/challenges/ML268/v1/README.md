# ML268 (v1): Lossless exponent/mantissa & delta-encoded activation bit-packing codecs for long-context KV compression

- **Checker family:** `BitwiseCodec` (`RaceToZero.Families.BitwiseCodec`)
- **Soundness theorem:** `RaceToZero.Families.BitwiseCodec.checkBitPack_sound`
- **Safe Bean block:** `codec`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact packed word transfers
- **Baseline total:** 48 | **Reference total:** 36
- **Provenance:** Clean-room Apache-2.0 - Long-Context KV Exponent/Mantissa & Delta Bit-Packing Codecs (clean-room frontier extension)

## Executable Scope
Exact lossless 64-bit word bit-packing of long-context KV exponent/mantissa and zigzag-delta activation streams (72x5b, 84x6b, 96x7b into 64-bit words).

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML268-1` | Tier 4 | 12 | 9 |
| `ML268-2` | Tier 4 | 16 | 12 |
| `ML268-3` | Tier 5 | 20 | 15 |
