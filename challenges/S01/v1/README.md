# S01 (v1) — Inclusive prefix sum

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Additions`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `S01-1` | `15` | `7` | `open` |
| `S01-2` | `28` | `10` | `open` |
| `S01-3` | `45` | `13` | `open` |
| **Total** | **`88`** | **`30`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/S01/v1/reference.sbean
python3 -m checkers.replay --input challenges/S01/v1/reference.sbean
```
