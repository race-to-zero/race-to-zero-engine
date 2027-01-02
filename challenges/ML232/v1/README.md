# ML232 v1 -- Composite non-power-of-2 Monarch, DCT-II and 4-stage butterfly factorizations

- **Checker family:** `StructuredFactorCircuit` (`RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total sparse factor nonzeros (nnz) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact integer sparse-factor matrix identity F_L ... F_1 = M over 15x15 (3x5) Monarch (225->120 nnz), 16x16 integer DCT-II C8 kron H2 (256->128 nnz), and 24x24 mixed-radix (2x3x2x2) butterfly-Monarch (208->200 nnz). Strictly non-duplicate against ML213-ML215.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML232-1` | `Tier 3` | `225` | `120` |
| `ML232-2` | `Tier 4` | `256` | `128` |
| `ML232-3` | `Frontier` | `208` | `200` |

## Scope Disclaimer

Exact integer sparse matrix factorization nonzero count only; excludes floating-point discretization error and GPU memory bandwidth.
