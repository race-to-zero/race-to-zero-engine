# ML064 v2 -- Wide-condition Shampoo inverse-square-root polynomial DAGs (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `PolyDAGApprox` (`RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Scalar/matrix multiplications (mul DAG nodes) (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML064 v1 (v1 archived untouched; v1 only covered [0.50, 1] at loose eps=0.12..0.22). Exact-rational PolyDAGApprox for x^(-1/2) on wide condition-number intervals [0.20, 1] (eps=0.020), [0.15, 1] (eps=0.018), and [0.12, 1] (eps=0.024); cost = mul nodes verified universally by checkPolyDAGApprox_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML064-v2-1` | `Tier 3` | `6` | `4` |
| `ML064-v2-2` | `Tier 4` | `8` | `5` |
| `ML064-v2-3` | `Frontier` | `9` | `5` |

## Equivalence Audit

Distinct from ML064 v1 (narrow [0.50, 1], eps=0.12..0.22) and all other PolyDAGApprox races: ML064 v2 probes steep inv_sqrt curvature down to x=0.12 with 6x-10x tighter error tolerance.
