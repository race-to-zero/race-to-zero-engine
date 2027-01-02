# ML210 (v1): Deterministic MXFP4 Block-Hadamard Outlier Flattening (H4/H8)

- **Checker family:** `HadamardOrthogonalCircuit` (`RaceToZero.Families.HadamardOrthogonalCircuit`)
- **Soundness theorem:** `RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound`
- **Safe Bean block:** `hadamard_orthogonal`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact worst-case squared outlier incoherence (x1000 ceiling)
- **Baseline total:** 63742 | **Reference total:** 10938
- **Provenance:** Clean-room Apache-2.0 — MXFP4 Pretraining Deterministic Hadamard (AMD MI355X, arXiv:2605.09825v2, 2026)

## Executable Scope
Exact integer orthogonal rotation circuit verification (zero square roots) minimizing worst-case squared incoherence ceiling on 16/24/32-dim outlier clusters.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML210-1` | 14448 | 2336 |
| `ML210-2` | 21334 | 4102 |
| `ML210-3` | 27960 | 4500 |
