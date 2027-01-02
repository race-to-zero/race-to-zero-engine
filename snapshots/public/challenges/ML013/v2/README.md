# ML013 v2 -- Multi-scale ridge spectral filter polynomial DAGs (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `PolyDAGApprox` (`RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Scalar/matrix multiplications (mul DAG nodes) (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML013 v1 (v1 archived untouched). Multi-output exact-rational PolyDAGApprox over [0, 1] simultaneously approximating 2-filter (lam in {1/2, 1/3}, eps=0.020), 3-filter (lam in {1/2, 1/3, 1/4}, eps=0.022), and 4-filter (lam in {1/2, 1/3, 1/4, 1/5}, eps=0.028) spectral banks; cost = shared mul nodes verified universally by checkPolyDAGApprox_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML013-v2-1` | `Tier 3` | `10` | `7` |
| `ML013-v2-2` | `Tier 4` | `18` | `10` |
| `ML013-v2-3` | `Frontier` | `24` | `13` |

## Equivalence Audit

Distinct from ML013 v1 (single-output loose eps=0.08..0.12) and all other PolyDAGApprox races: ML013 v2 couples 2/3/4 distinct ridge parameters in one shared multi-output DAG.
