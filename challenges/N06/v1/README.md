# N06 (v1) — Squared distance matrix

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Multiplications with an addition cap`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `N06-1` | `9` | `3` | `open` |
| `N06-2` | `18` | `6` | `open` |
| `N06-3` | `30` | `10` | `open` |
| **Total** | **`57`** | **`19`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/N06/v1/reference.sbean
python3 -m checkers.replay --input challenges/N06/v1/reference.sbean
```
