# N01 (v1) — Stencil sweep

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Slow-memory block transfers`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `N01-1` | `59` | `33` | `open` |
| `N01-2` | `88` | `33` | `open` |
| `N01-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`109`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/N01/v1/reference.sbean
python3 -m checkers.replay --input challenges/N01/v1/reference.sbean
```
