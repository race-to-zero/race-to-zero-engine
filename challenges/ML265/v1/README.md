# ML265 (v1): Large sparse reverse/mixed-mode AD Jacobian-accumulation vertex elimination DAGs (N=38, 54, 70)

- **Checker family:** `GraphElimination` (`RaceToZero.Families.GraphElimination`)
- **Soundness theorem:** `RaceToZero.Families.GraphElimination.checkJacobianElim_sound`
- **Safe Bean block:** `graph_elim`
- **Contract classification:** `complete_problem`
- **Work unit:** Structural Markowitz multiplications
- **Baseline total:** 1509 | **Reference total:** 705
- **Provenance:** Clean-room Apache-2.0 - Large-Scale Hybrid SSM-Transformer AD Jacobian Accumulation (clean-room frontier extension)

## Executable Scope
Exact mixed-mode AD vertex-elimination Jacobian accumulation over large sparse dual-pathway Transformer+SSM+MoE DAGs with 38/54/70 intermediates (48/64/80 total nodes).

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML265-1` | Tier 4 | 353 | 186 |
| `ML265-2` | Tier 4 | 503 | 235 |
| `ML265-3` | Tier 5 | 653 | 284 |
