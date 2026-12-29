# I05 (v1) — Bilinear resampling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Integer multiplications with capped additions`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `I05-1` | `8` | `2` | `open` |
| `I05-2` | `12` | `3` | `open` |
| `I05-3` | `16` | `4` | `open` |
| **Total** | **`36`** | **`9`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/I05/v1/reference.sbean
python3 -m checkers.replay --input challenges/I05/v1/reference.sbean
```
