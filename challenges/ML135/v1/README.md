# ML135 (v1): MXFP4 block-scaled inner product exact integer decomposition

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 24 | **Reference total:** 17

## Executable Scope
Exact FP4 E2M1 3-way Karatsuba and hybrid decompositions for microscaling MXFP4 block-scaled integer domains ([-10,9]x[-10,9], [-12,11]x[-10,9], [-16,15]x[-8,7]).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML135-1` | 9 | 6 |
| `ML135-2` | 9 | 6 |
| `ML135-3` | 6 | 5 |
