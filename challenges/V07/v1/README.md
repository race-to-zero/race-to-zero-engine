# V07 (v1) — Capacity-limited expert routing

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

> **Scope:** Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ExactTilingSchedule.checkGroupedPacking_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Temporary bytes read and written under fixed local storage and recomputation limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `V07-1` | `128` | `96` | `open` |
| `V07-2` | `160` | `104` | `open` |
| `V07-3` | `224` | `80` | `open` |
| **Total** | **`512`** | **`280`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/V07/v1/reference.sbean
python3 -m checkers.replay --input challenges/V07/v1/reference.sbean
```
