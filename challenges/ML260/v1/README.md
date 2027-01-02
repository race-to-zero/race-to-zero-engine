# ML260 (v1): High-dynamic-range coprime FP4/FP6 RNS modular GEMM with asymmetric residue channels

- **Checker family:** `RNSAlphabetGEMM` (`RaceToZero.Families.RNSAlphabetGEMM`)
- **Soundness theorem:** `RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound`
- **Safe Bean block:** `rns_alphabet_gemm`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact low-precision GEMM rank count
- **Baseline total:** 84 | **Reference total:** 40
- **Provenance:** Clean-room Apache-2.0 - Ozaki-II / RNS-FP4/FP6 Blackwell High-Dynamic-Range GEMM (clean-room frontier extension)

## Executable Scope
Exact integer RNS-CRT coprime moduli selection and rank-r modular bilinear congruence synthesis over scaled FP4 E2M1 and gapped FP6 alphabets at frontier CRT bounds (25M to 500M) under tight asymmetric accumulator ceilings.

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML260-1` | Tier 4 | 28 | 12 |
| `ML260-2` | Tier 4 | 28 | 15 |
| `ML260-3` | Tier 5 | 28 | 13 |
