# ML214 (v1): Circulant, Toeplitz & Causal Prefix-Scan Sparse Factorizations

- **Checker family:** `StructuredFactorCircuit` (`RaceToZero.Families.StructuredFactorCircuit`)
- **Soundness theorem:** `RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound`
- **Safe Bean block:** `structured_factor`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total sparse factor nonzeros (nnz)
- **Baseline total:** 552 | **Reference total:** 312
- **Provenance:** Clean-room Apache-2.0 — Monarch Matrices / Linear Attention Prefix Operators (arXiv:2204.00595v1)

## Executable Scope
Exact integer sparse-factor chains for 12x12 circulant, 16x16 causal prefix-sum (136->80 nnz), and 20x20 multi-scale Toeplitz/circulant operators.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML214-1` | 96 | 72 |
| `ML214-2` | 136 | 80 |
| `ML214-3` | 320 | 160 |
