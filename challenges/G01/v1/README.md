# G01 (v1) — Breadth-first traversal

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.PermutationCache.checkPermCache_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Index and value block reads under a fixed cache and preprocessing budget`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `G01-1` | `59` | `32` | `open` |
| `G01-2` | `88` | `33` | `open` |
| `G01-3` | `117` | `43` | `open` |
| **Total** | **`264`** | **`108`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/G01/v1/reference.sbean
python3 -m checkers.replay --input challenges/G01/v1/reference.sbean
```
