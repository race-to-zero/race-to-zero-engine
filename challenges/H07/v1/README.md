# H07 (v1) — Discrete cosine transform

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplications under fixed addition and storage caps`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `H07-1` | `8` | `4` | `open` |
| `H07-2` | `16` | `8` | `open` |
| `H07-3` | `24` | `12` | `open` |
| **Total** | **`48`** | **`24`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/H07/v1/reference.sbean
python3 -m checkers.replay --input challenges/H07/v1/reference.sbean
```
