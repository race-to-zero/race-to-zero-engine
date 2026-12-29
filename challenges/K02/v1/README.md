# K02 (v1) — Nearest-neighbour classification

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplications under fixed addition and storage caps`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K02-1` | `144` | `96` | `open` |
| `K02-2` | `256` | `128` | `open` |
| `K02-3` | `400` | `160` | `open` |
| **Total** | **`800`** | **`384`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K02/v1/reference.sbean
python3 -m checkers.replay --input challenges/K02/v1/reference.sbean
```
