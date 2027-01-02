# ML215 (v1): ButterflyMoE / SWIFT Block-Scattered Monarch Mixers

- **Checker family:** `StructuredFactorCircuit` (`RaceToZero.Families.StructuredFactorCircuit`)
- **Soundness theorem:** `RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound`
- **Safe Bean block:** `structured_factor`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total sparse factor nonzeros (nnz)
- **Baseline total:** 800 | **Reference total:** 392
- **Provenance:** Clean-room Apache-2.0 — ButterflyMoE / Video Monarch / SWIFT Block-Scattered Mixers (arXiv:2601.13563v5, arXiv:2610.41665v1, 2026)

## Executable Scope
Exact integer 2-stage and multi-stage Monarch/SWIFT sparse factorizations over 12x12, 16x16, and 20x20 structured mixers (up to 400->180 nnz).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML215-1` | 144 | 84 |
| `ML215-2` | 256 | 128 |
| `ML215-3` | 400 | 180 |
