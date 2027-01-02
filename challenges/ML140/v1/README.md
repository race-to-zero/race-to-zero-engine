# ML140 (v1): Stochastic-depth layer-drop control-variate estimator

- **Checker family:** `UnbiasedEstimator` (`RaceToZero.Families.UnbiasedEstimator`)
- **Soundness theorem:** `RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact charged expected work (selection + overhead + active reads)
- **Baseline total:** 256 | **Reference total:** 88

## Executable Scope
Finite exact-rational control-variate layer-drop residual gradient estimators with explicitly charged anchor overhead (4/6/8 layers).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML140-1` | 54 | 18 |
| `ML140-2` | 80 | 32 |
| `ML140-3` | 122 | 38 |
