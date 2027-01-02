# ML211 (v1): SpinQuant Multi-Stage Signed Butterfly Coherence Minimization

- **Checker family:** `HadamardOrthogonalCircuit` (`RaceToZero.Families.HadamardOrthogonalCircuit`)
- **Soundness theorem:** `RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound`
- **Safe Bean block:** `hadamard_orthogonal`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact worst-case squared outlier incoherence (x1000 ceiling)
- **Baseline total:** 46578 | **Reference total:** 14360
- **Provenance:** Clean-room Apache-2.0 — SpinQuant Learned Rotations for LLM Quantization (arXiv:2405.16406v4, 2024)

## Executable Scope
Exact integer depth-3 signed block-Hadamard coherence minimization across 16/32/48-dim adversarial dual-cluster activation ensembles.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML211-1` | 5934 | 3789 |
| `ML211-2` | 11594 | 5106 |
| `ML211-3` | 29050 | 5465 |
