# ML063 v2 -- Composite reciprocal-sqrt, smooth-clip, and spectral-filter polynomial DAGs (v2)

- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `ML063 v1`)
- **Checker family:** `PolyDAGApprox` (`RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Scalar/matrix multiplications (mul DAG nodes) (minimize)

## Scope

Harder v2 successor to archived PROVEN_OPTIMAL ML063 v1 (v1 archived untouched; v1 was loose single-output sign_one). Multi-output exact-rational PolyDAGApprox coupling inv_sqrt + smooth_clip + spectral_filter(1/3, 1/5) over [0.30, 1] (eps=0.022), [0.25, 1] (eps=0.024), and [0.22, 1] (eps=0.026); verified universally by checkPolyDAGApprox_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML063-v2-1` | `Tier 3` | `8` | `5` |
| `ML063-v2-2` | `Tier 4` | `15` | `9` |
| `ML063-v2-3` | `Frontier` | `20` | `12` |

## Equivalence Audit

Strictly distinct from ML013 v2 (pure spectral banks on [0,1]), ML029 v2 (symmetric odd [-1,1]), and ML064 v2 (single-output inv_sqrt): ML063 v2 couples heterogeneous inv_sqrt + smooth_clip + spectral filters in one shared DAG.
