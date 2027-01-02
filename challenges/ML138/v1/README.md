# ML138 (v1): Certified zero-bias sparse backpropagation estimator

- **Checker family:** `UnbiasedEstimator` (`RaceToZero.Families.UnbiasedEstimator`)
- **Soundness theorem:** `RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact charged expected work (selection + overhead + active reads)
- **Baseline total:** 202 | **Reference total:** 74

## Executable Scope
Finite exact-rational Horvitz-Thompson coordinate-block sparse backprop estimators over 4/6/8 coordinates.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML138-1` | 44 | 24 |
| `ML138-2` | 58 | 22 |
| `ML138-3` | 100 | 28 |
