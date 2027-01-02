# ML206 (v1): Gapped Sub-FP4 & FP6 RNS-CRT High-Dynamic-Range Emulation

- **Checker family:** `RNSAlphabetGEMM` (`RaceToZero.Families.RNSAlphabetGEMM`)
- **Soundness theorem:** `RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound`
- **Safe Bean block:** `rns_alphabet_gemm`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact low-precision GEMM rank count
- **Baseline total:** 68 | **Reference total:** 25
- **Provenance:** Clean-room Apache-2.0 — FP4/FP6 Non-Contiguous Hardware Alphabet RNS-GEMM (arXiv:2609.37693v1, 2026)

## Executable Scope
Exact RNS-CRT moduli selection and rank-r bilinear congruence synthesis over gapped sub-FP4 (no +-12) and gapped FP6 alphabets (crt_bound 120K to 12M).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML206-1` | 20 | 6 |
| `ML206-2` | 24 | 9 |
| `ML206-3` | 24 | 10 |
