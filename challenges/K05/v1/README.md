# K05 (v1) — Gaussian mixture expectation

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplications under fixed addition and storage caps`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K05-1` | `128` | `104` | `open` |
| `K05-2` | `160` | `80` | `open` |
| `K05-3` | `224` | `152` | `open` |
| **Total** | **`512`** | **`336`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K05/v1/reference.sbean
python3 -m checkers.replay --input challenges/K05/v1/reference.sbean
```
