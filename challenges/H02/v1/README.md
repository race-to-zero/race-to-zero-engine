# H02 (v1) — Householder reflector chain

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Modelled slow-memory block transfers under fixed cache and recomputation limits`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `H02-1` | `59` | `32` | `open` |
| `H02-2` | `88` | `33` | `open` |
| `H02-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`108`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/H02/v1/reference.sbean
python3 -m checkers.replay --input challenges/H02/v1/reference.sbean
```
