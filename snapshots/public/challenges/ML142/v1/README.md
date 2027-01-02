# ML142 (v1): Block-sparse attention unbiased sampling estimator

- **Checker family:** `UnbiasedEstimator` (`RaceToZero.Families.UnbiasedEstimator`)
- **Soundness theorem:** `RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact charged expected work (selection + overhead + active reads)
- **Baseline total:** 367 | **Reference total:** 115

## Executable Scope
Finite exact-rational control-variate block-sparse attention gradient estimators over 6/8/10 attention blocks.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML142-1` | 99 | 39 |
| `ML142-2` | 106 | 34 |
| `ML142-3` | 162 | 42 |
