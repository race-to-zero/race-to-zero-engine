# K07 (v1) — Logistic regression curvature

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiply-adds including padding and recomputation under fixed auxiliary limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K07-1` | `128` | `104` | `open` |
| `K07-2` | `160` | `112` | `open` |
| `K07-3` | `224` | `128` | `open` |
| **Total** | **`512`** | **`344`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K07/v1/reference.sbean
python3 -m checkers.replay --input challenges/K07/v1/reference.sbean
```
