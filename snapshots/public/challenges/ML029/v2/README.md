# ML029 v2 -- Symmetric smooth clipping and coupled spectral gating DAGs (v2)

- **Status:** `open` / `open` (live in `open_races.json`)
- **Checker family:** `PolyDAGApprox` (`RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Scalar/matrix multiplications (mul DAG nodes) (minimize)

## Scope

Harder v2 successor to PROVEN_OPTIMAL ML029 v1 (v1 archived untouched). Exact-rational PolyDAGApprox on full symmetric [-1, 1] requiring tight odd smooth_clip (eps=0.025), 2-output smooth_clip + spectral_filter(1) (eps=0.026), and 3-output smooth_clip + spectral_filter(1, 2/3) (eps=0.040); cost = shared mul nodes verified universally by checkPolyDAGApprox_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML029-v2-1` | `Tier 3` | `6` | `4` |
| `ML029-v2-2` | `Tier 4` | `12` | `5` |
| `ML029-v2-3` | `Frontier` | `18` | `6` |

## Equivalence Audit

Distinct from ML029 v1 (loose eps=0.08..0.14 single-output) and ML013 v2 ([0,1] pure spectral banks): ML029 v2 operates over symmetric [-1, 1] with the non-smooth second-derivative kink of x/(1+|x|) at x=0.
