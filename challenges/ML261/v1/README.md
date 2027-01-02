# ML261 (v1): Multi-limb (4-5 limb) mixed FP4/INT8/INT16 adaptive weight codec with heavy-tailed outliers

- **Checker family:** `AdaptiveWeightEncoding` (`RaceToZero.Families.AdaptiveWeightEncoding`)
- **Soundness theorem:** `RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound`
- **Safe Bean block:** `adaptive_weight_enc`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)
- **Baseline total:** 61012 | **Reference total:** 39037
- **Provenance:** Clean-room Apache-2.0 - Multi-Limb Heavy-Tailed Adaptive Weight Encoding (clean-room frontier extension)

## Executable Scope
Exact 4x4, 4x5, and 5x5 multi-limb free-basis adaptive weight encoding over scaled FP4 E2M1 and gapped FP6 covering heavy-tailed symmetric/asymmetric outlier ranges up to [-175, 175].

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML261-1` | Tier 4 | 16004 | 10016 |
| `ML261-2` | Tier 4 | 20004 | 14012 |
| `ML261-3` | Tier 5 | 25004 | 15009 |
