# ML212 (v1): Cross-Block Permutation + Hadamard Rotation for Composite Hidden States

- **Checker family:** `HadamardOrthogonalCircuit` (`RaceToZero.Families.HadamardOrthogonalCircuit`)
- **Soundness theorem:** `RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound`
- **Safe Bean block:** `hadamard_orthogonal`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact worst-case squared outlier incoherence (x1000 ceiling)
- **Baseline total:** 67332 | **Reference total:** 15602
- **Provenance:** Clean-room Apache-2.0 — MXFP4 / SpinQuant Composite-Dimension Hardware Hadamard Rotations (2024-2026)

## Executable Scope
Exact integer cross-block Hadamard rotation synthesis on composite/wide dimensions (dim in {24, 48, 64}, max_block <= 16) with strided multi-head outlier ensembles.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML212-1` | 12094 | 4194 |
| `ML212-2` | 23935 | 5272 |
| `ML212-3` | 31303 | 6136 |
