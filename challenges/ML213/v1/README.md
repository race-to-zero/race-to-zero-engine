# ML213 (v1): Butterfly & Kronecker Exact Walsh-Hadamard Factorization

- **Checker family:** `StructuredFactorCircuit` (`RaceToZero.Families.StructuredFactorCircuit`)
- **Soundness theorem:** `RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound`
- **Safe Bean block:** `structured_factor`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total sparse factor nonzeros (nnz)
- **Baseline total:** 896 | **Reference total:** 392
- **Provenance:** Clean-room Apache-2.0 — ButterflyQuant / Monarch Matrices (arXiv:2204.00595v1, arXiv:2509.09679v3)

## Executable Scope
Exact integer sparse-factor matrix identity F_L ... F_1 = M over 8x8, 16x16 signed Hadamard and 24x24 Kronecker-Hadamard operators (64->48, 256->128, 576->216 nnz).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML213-1` | 64 | 48 |
| `ML213-2` | 256 | 128 |
| `ML213-3` | 576 | 216 |
