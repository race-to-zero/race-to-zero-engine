# ML205 (v1): Accumulator-Capped Hopper/Blackwell FP4 RNS-CRT Partitioning

- **Checker family:** `RNSAlphabetGEMM` (`RaceToZero.Families.RNSAlphabetGEMM`)
- **Soundness theorem:** `RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound`
- **Safe Bean block:** `rns_alphabet_gemm`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact low-precision GEMM rank count
- **Baseline total:** 60 | **Reference total:** 31
- **Provenance:** Clean-room Apache-2.0 — Hopper/Blackwell Accumulator-Bounded RNS-FP4 GEMM (arXiv:2609.37693v1, 2026)

## Executable Scope
Exact accumulator-bounded RNS-CRT synthesis with tight per-group amplitude caps (acc_cap/K in {36, 16}) over scaled FP4 E2M1.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML205-1` | 16 | 8 |
| `ML205-2` | 20 | 10 |
| `ML205-3` | 24 | 13 |
