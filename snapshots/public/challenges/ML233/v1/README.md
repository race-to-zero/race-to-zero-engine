# ML233 v1 -- HiPPO-LegS, S4 DPLR and Mamba-2 SSD structured transition factorizations

- **Checker family:** `StructuredFactorCircuit` (`RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact total sparse factor nonzeros (nnz) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact integer rectangular-intermediate sparse factorizations (F_L ... F_1 = M) for HiPPO-LegS 16x16 (136->92 nnz), S4 tridiagonal+rank-2 DPLR 16x16 (227->126 nnz), and Mamba-2 SSD causal rank-2 semiseparable 20x20 (198->170 nnz).

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML233-1` | `Tier 3` | `136` | `92` |
| `ML233-2` | `Tier 4` | `227` | `126` |
| `ML233-3` | `Frontier` | `198` | `170` |

## Scope Disclaimer

Exact integer sparse matrix factorization nonzero count only; excludes floating-point discretization error and GPU memory bandwidth.
