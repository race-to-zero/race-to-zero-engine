# N02 (v1) — Batched polynomial evaluation

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Multiplications with an addition cap`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `N02-1` | `10` | `6` | `open` |
| `N02-2` | `15` | `9` | `open` |
| `N02-3` | `20` | `12` | `open` |
| **Total** | **`45`** | **`27`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/N02/v1/reference.sbean
python3 -m checkers.replay --input challenges/N02/v1/reference.sbean
```
