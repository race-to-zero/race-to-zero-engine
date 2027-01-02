# ML204 (v1): FP4 E2M1 RNS-CRT Exact GEMM Moduli & Congruence Selection

- **Checker family:** `RNSAlphabetGEMM` (`RaceToZero.Families.RNSAlphabetGEMM`)
- **Soundness theorem:** `RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound`
- **Safe Bean block:** `rns_alphabet_gemm`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact low-precision GEMM rank count
- **Baseline total:** 60 | **Reference total:** 26
- **Provenance:** Clean-room Apache-2.0 — Ozaki-II / RNS-FP4 Tensor Core GEMM Emulation (arXiv:2609.37693v1, 2026)

## Executable Scope
Exact integer RNS-CRT coprime moduli selection and rank-r modular bilinear congruence synthesis over scaled FP4 E2M1 {0, +-1, +-2, +-3, +-4, +-6, +-8, +-12} (crt_bound 50K to 6.5M).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML204-1` | 16 | 7 |
| `ML204-2` | 20 | 8 |
| `ML204-3` | 24 | 11 |
