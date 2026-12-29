# S02 (v1) — Segmented scan

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Binary combines at fixed span`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `S02-1` | `6` | `4` | `open` |
| `S02-2` | `12` | `6` | `open` |
| `S02-3` | `20` | `8` | `open` |
| **Total** | **`38`** | **`18`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/S02/v1/reference.sbean
python3 -m checkers.replay --input challenges/S02/v1/reference.sbean
```
