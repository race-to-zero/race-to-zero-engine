# ML141 (v1): Importance-weighted non-uniform gradient estimator

- **Checker family:** `UnbiasedEstimator` (`RaceToZero.Families.UnbiasedEstimator`)
- **Soundness theorem:** `RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact charged expected work (selection + overhead + active reads)
- **Baseline total:** 276 | **Reference total:** 100

## Executable Scope
Finite exact-rational non-uniform importance-weighted Horvitz-Thompson estimators allocating higher inclusion probability to heavy gradient blocks (4/6/8 coords).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML141-1` | 68 | 28 |
| `ML141-2` | 76 | 28 |
| `ML141-3` | 132 | 44 |
