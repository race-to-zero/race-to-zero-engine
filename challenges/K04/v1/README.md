# K04 (v1) — PCA covariance formation

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplications under fixed addition and storage caps`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `K04-1` | `12` | `3` | `open` |
| `K04-2` | `24` | `6` | `open` |
| `K04-3` | `40` | `10` | `open` |
| **Total** | **`76`** | **`19`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/K04/v1/reference.sbean
python3 -m checkers.replay --input challenges/K04/v1/reference.sbean
```
