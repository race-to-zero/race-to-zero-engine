# ML136 (v1): FP8-E4M3 x INT4 mixed-precision accumulate decomposition

- **Checker family:** `ExactLowPrecArith` (`RaceToZero.Families.ExactLowPrecArith`)
- **Soundness theorem:** `RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact FP4 E2M1 scalar products per integer multiplication
- **Baseline total:** 18 | **Reference total:** 15

## Executable Scope
Exact FP4 E2M1 mixed-width decompositions for wide-weight x narrow-activation LLM GEMV/GEMM inner products ([-20,19]x[-6,5], [-24,23]x[-6,5], [-28,27]x[-5,4]).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML136-1` | 6 | 5 |
| `ML136-2` | 6 | 5 |
| `ML136-3` | 6 | 5 |
