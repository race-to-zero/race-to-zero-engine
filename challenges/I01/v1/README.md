# I01 (v1) — Image edge filters

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Binary additions and subtractions`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `I01-1` | `9` | `8` | `open` |
| `I01-2` | `15` | `12` | `open` |
| `I01-3` | `21` | `16` | `open` |
| **Total** | **`45`** | **`36`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/I01/v1/reference.sbean
python3 -m checkers.replay --input challenges/I01/v1/reference.sbean
```
