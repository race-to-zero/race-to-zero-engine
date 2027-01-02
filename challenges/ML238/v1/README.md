# ML238 v1 -- High-width 2D Winograd F(4x2,3x3) and 2D Toom-Cook linear transform DAGs

- **Checker family:** `ArithmeticCircuit` (`RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Pure add/sub operations (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact straight-line integer add/sub linear DAG synthesis over Z for high-width 2D transforms strictly beyond ML117: Winograd F(4x2,3x3) output A^T_4 kron A^T_2 (8x24), 2D Toom-3 evaluation E_5 kron E_5 (25x9), and Winograd F(4x2,3x3) data B^T_4 kron B^T_2 (24x24). Constant scalings charged explicitly.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML238-1` | `Tier 3` | `87` | `54` |
| `ML238-2` | `Tier 4` | `67` | `48` |
| `ML238-3` | `Frontier` | `328` | `107` |

## Scope Disclaimer

Exact integer add/sub op count only; excludes elementwise Hadamard multiplications, rational denominators, floating-point rounding, and GPU register pressure.
