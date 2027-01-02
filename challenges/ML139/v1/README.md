# ML139 (v1): MoE expert-drop unbiased routing gradient estimator

- **Checker family:** `UnbiasedEstimator` (`RaceToZero.Families.UnbiasedEstimator`)
- **Soundness theorem:** `RaceToZero.Families.UnbiasedEstimator.checkHorvitzThompson_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact charged expected work (selection + overhead + active reads)
- **Baseline total:** 266 | **Reference total:** 90

## Executable Scope
Finite exact-rational Horvitz-Thompson expert-subset routing gradient estimators over 6/8/10 expert channels.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML139-1` | 77 | 41 |
| `ML139-2` | 84 | 24 |
| `ML139-3` | 105 | 25 |
