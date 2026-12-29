# K08 (v1) — Histogram tree split

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Binary additions and subtractions under fixed depth and storage limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K08-1` | `16` | `9` | `open` |
| `K08-2` | `36` | `13` | `open` |
| `K08-3` | `64` | `17` | `open` |
| **Total** | **`116`** | **`39`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K08/v1/reference.sbean
python3 -m checkers.replay --input challenges/K08/v1/reference.sbean
```
