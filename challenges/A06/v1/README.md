# A06 (v1) — Attention with a fixed block mask

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkExactMaskCover_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Dense scalar products after tiling`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `A06-1` | `64` | `44` | `open` |
| `A06-2` | `144` | `84` | `open` |
| `A06-3` | `256` | `136` | `open` |
| **Total** | **`464`** | **`264`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/A06/v1/reference.sbean
python3 -m checkers.replay --input challenges/A06/v1/reference.sbean
```
