# ML137 (v1): Outlier-split low-precision accumulate exact FP4 decomposition

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 21 | **Reference total:** 16

## Executable Scope
Exact FP4 E2M1 bilinear decompositions for high-dynamic-range outlier-channel quantized activations ([-14,13]x[-10,9], [-22,21]x[-6,5], [-32,31]x[-5,4]).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML137-1` | 9 | 6 |
| `ML137-2` | 6 | 5 |
| `ML137-3` | 6 | 5 |
