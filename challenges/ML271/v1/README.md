# ML271 (v1): High-fanin exact MXFP4/FP8/BF16 multi-limb bilinear dot-product & compensated summation arithmetic

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Safe Bean block:** `exact_lowprec`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 37 | **Reference total:** 25
- **Provenance:** Clean-room Apache-2.0 - High-Fanin Exact MXFP4/FP8 Multi-Limb Bilinear Arithmetic Networks (clean-room frontier extension)

## Executable Scope
Exhaustive exact integer bilinear multiplication via FP4 E2M1 slices over high-fanin multi-limb signed domains ([-20,19]x[-16,15], [-32,31]x[-12,11], [-24,23]x[-24,23]) with bounded two's-complement accumulators.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML271-1` | Tier 4 | 9 | 6 |
| `ML271-2` | Tier 4 | 12 | 9 |
| `ML271-3` | Tier 5 | 16 | 10 |
