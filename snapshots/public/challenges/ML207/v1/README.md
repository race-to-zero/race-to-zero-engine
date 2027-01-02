# ML207 (v1): Symmetric FP4 E2M1 Adaptive Weight Encoding (INT5/INT7/INT8)

- **Checker family:** `AdaptiveWeightEncoding` (`RaceToZero.Families.AdaptiveWeightEncoding`)
- **Soundness theorem:** `RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound`
- **Safe Bean block:** `adaptive_weight_enc`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)
- **Baseline total:** 22109 | **Reference total:** 15068
- **Provenance:** Clean-room Apache-2.0 — Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)

## Executable Scope
Exact symmetric AWE bilinear matrix identity and 100% contiguous witness coverage over FP4 E2M1 for [-24,24], [-63,63], and [-127,127] (p=q in {2,3}).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML207-1` | 4036 | 3016 |
| `ML207-2` | 9009 | 6016 |
| `ML207-3` | 9064 | 6036 |
