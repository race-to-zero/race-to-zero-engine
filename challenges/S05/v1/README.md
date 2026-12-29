# S05 (v1) — Stable expert dispatch

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Modelled block movements`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `S05-1` | `59` | `33` | `open` |
| `S05-2` | `88` | `33` | `open` |
| `S05-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`109`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/S05/v1/reference.sbean
python3 -m checkers.replay --input challenges/S05/v1/reference.sbean
```
