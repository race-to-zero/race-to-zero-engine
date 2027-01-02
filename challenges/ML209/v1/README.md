# ML209 (v1): High-Range 4-Limb & Gapped Sub-Alphabet Dyadic AWE

- **Checker family:** `AdaptiveWeightEncoding` (`RaceToZero.Families.AdaptiveWeightEncoding`)
- **Soundness theorem:** `RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound`
- **Safe Bean block:** `adaptive_weight_enc`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact AWE GEMM-plane lexicographic score (r*1000 + acc_peak)
- **Baseline total:** 41017 | **Reference total:** 25089
- **Provenance:** Clean-room Apache-2.0 — Adaptive Weight Encoding on FP4 Tensor Cores (arXiv:2609.24519v2, 2026)

## Executable Scope
Exact 3-limb gapped sub-FP4 and 4-limb FP4 E2M1 AWE synthesis (16 -> 10 pairwise and 16 -> 9 recursive Karatsuba; Toom-Cook / dyadic headroom open).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML209-1` | 9009 | 6064 |
| `ML209-2` | 16004 | 10016 |
| `ML209-3` | 16004 | 9009 |
