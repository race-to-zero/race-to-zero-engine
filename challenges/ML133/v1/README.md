# ML133 (v1): FP4-E2M1 exact dot product over asymmetric 5-level signed domains

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 12 | **Reference total:** 9

## Executable Scope
Exact FP4 E2M1 bilinear decompositions for narrow symmetric and asymmetric low-bit quantized dot products ([-7,6]x[-9,8], [-9,8]x[-9,8], [-10,9]x[-8,7]).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML133-1` | 4 | 3 |
| `ML133-2` | 4 | 3 |
| `ML133-3` | 4 | 3 |
