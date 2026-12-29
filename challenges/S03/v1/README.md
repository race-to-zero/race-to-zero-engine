# S03 (v1) — Affine recurrence

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Multiplications at fixed depth and addition budget`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `S03-1` | `8` | `3` | `open` |
| `S03-2` | `13` | `4` | `open` |
| `S03-3` | `19` | `5` | `open` |
| **Total** | **`40`** | **`12`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/S03/v1/reference.sbean
python3 -m checkers.replay --input challenges/S03/v1/reference.sbean
```
