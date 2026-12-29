# H08 (v1) — Polyphase resampling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiply-adds including padding and recomputation under fixed auxiliary limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `H08-1` | `10` | `6` | `open` |
| `H08-2` | `15` | `9` | `open` |
| `H08-3` | `20` | `12` | `open` |
| **Total** | **`45`** | **`27`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/H08/v1/reference.sbean
python3 -m checkers.replay --input challenges/H08/v1/reference.sbean
```
