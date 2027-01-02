# ML134 (v1): INT4 asymmetric slice matmul exact FP4 decomposition

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 16 | **Reference total:** 13

## Executable Scope
Exact FP4 E2M1 bilinear decompositions for asymmetric INT4xINT5 and INT5xINT4 activation-weight matmul slices ([-8,7]x[-12,11], [-12,11]x[-8,7], [-11,10]x[-9,8]).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML134-1` | 6 | 5 |
| `ML134-2` | 6 | 5 |
| `ML134-3` | 4 | 3 |
