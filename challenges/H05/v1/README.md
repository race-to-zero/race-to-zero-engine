# H05 (v1) — Tridiagonal batch solve

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplications under fixed addition and storage caps`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `H05-1` | `8` | `2` | `open` |
| `H05-2` | `12` | `3` | `open` |
| `H05-3` | `16` | `4` | `open` |
| **Total** | **`36`** | **`9`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/H05/v1/reference.sbean
python3 -m checkers.replay --input challenges/H05/v1/reference.sbean
```
