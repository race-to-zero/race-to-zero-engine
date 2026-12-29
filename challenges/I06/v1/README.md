# I06 (v1) — Vertex transforms

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scalar multiplies under a storage and add cap`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `I06-1` | `8` | `4` | `open` |
| `I06-2` | `12` | `6` | `open` |
| `I06-3` | `16` | `8` | `open` |
| **Total** | **`36`** | **`18`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/I06/v1/reference.sbean
python3 -m checkers.replay --input challenges/I06/v1/reference.sbean
```
