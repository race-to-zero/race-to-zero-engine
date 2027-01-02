# ML208 (v1): Asymmetric Mixed-Precision FP4 E2M1 AWE (W5A7 / W6A8 / W7A8)

- **Checker family:** `AdaptiveWeightEncoding` (`RaceToZero.Families.AdaptiveWeightEncoding`)
- **Soundness theorem:** `RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound`
- **Safe Bean block:** `adaptive_weight_enc`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)
- **Baseline total:** 24066 | **Reference total:** 19044
- **Provenance:** Clean-room Apache-2.0 — Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)

## Executable Scope
Exact asymmetric (2x3 and 3x4 limb) AWE synthesis over FP4 E2M1 with contiguous witness coverage for [-15,15]x[-63,63], [-31,31]x[-127,127], and [-63,63]x[-127,127].

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML208-1` | 6009 | 5016 |
| `ML208-2` | 6048 | 5016 |
| `ML208-3` | 12009 | 9012 |
